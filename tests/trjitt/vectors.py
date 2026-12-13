"""Deterministic Solana input buffers for two pinned mainnet programs.

No wallets or RPC. All account addresses and data except the program IDs
and SPL Token program are synthetic. Clock is at slot 1, Unix timestamp 0.
"""
from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
MARKET = "AE7m5Xh5aSFEBLsxV2Jukm87yswsC7QnNAt8iSvLkJEj"
AMM = "E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs"
SPL = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
ELFS = {
    MARKET: ("build/market-instant.so", "75df0a68b74f59f6d97d6bc7b9f6d530d66362be63840eb53251f362946405f4"),
    AMM: ("tests/programs/lean_amm_v2.so", "487a7a9b77bdb4a2f12bea1482d107440af0ebce31aad5214338e36756d8e640"),
}


def address(key):
    alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    x = 0
    for c in key:
        x = x * 58 + alphabet.index(c)
    return x.to_bytes(32, "big")


def tag(name):
    return sha256(("lean-client/fixture/" + name).encode()).digest()


def word(n):
    return struct.pack("<Q", n)


def fields(data, pairs):
    result = bytearray(data)
    for offset, b in pairs:
        if offset + len(b) > len(data):
            raise ValueError("field outside account")
        result[offset:offset + len(b)] = b
    return bytes(result)


@dataclass(frozen=True)
class Account:
    name: str
    owner: bytes = bytes(32)
    data: bytes = b""
    funds: int = 10_000_000
    signer: bool = False
    writable: bool = True

    def encode(self):
        # Aligned loader ABI. No duplicates, resizing, or executable accounts.
        return (struct.pack("<BBBBI", 255, self.signer, self.writable, 0, len(self.data))
                + tag(self.name) + self.owner + word(self.funds) + word(len(self.data))
                + self.data + bytes(10240 + (-len(self.data) % 8)) + bytes([255]) * 8)


def abi(program, accounts, instruction):
    if len({a.name for a in accounts}) != len(accounts):
        raise ValueError("duplicate accounts need a different encoding")
    return (word(len(accounts)) + b"".join(a.encode() for a in accounts)
            + word(len(instruction)) + instruction + address(program))


def case(name, program, ix, before, after=None, error=0):
    if bool(error) == bool(after):
        raise ValueError("specify either a success state or a custom error")
    final = before if error else after
    if sum(a.funds for a in before) != sum(a.funds for a in final):
        raise ValueError("expected payout is not conserved")
    return name, program, error, abi(program, before, ix), abi(program, final, ix)


def market():
    config = Account("config", address(MARKET), fields(bytes(296), [
        (0, b"LPMCONF3"), (8, tag("admin")), (40, tag("checker")),
        (72, tag("fees")), (144, word(172800)), (152, word(3600)), (216, word(86400))]),
        writable=False)
    checker = Account("checker", signer=True, writable=False)
    winner, fee, sponsor = map(Account, ["winner", "fees", "sponsor"])
    # One submission in an open, zero-delay SOL vault. Start after funding.
    base = 4_120_320
    bounty = Account("bounty", address(MARKET), fields(bytes(464), [
        (0, b"LPMBNTY2\x01"), (12, struct.pack("<I", 1)), (16, tag("config")),
        (48, tag("sponsor")), (144, tag("fees")), (176, word(base)),
        (184, word(86400)), (192, word(3600)), (208, address(AMM)),
        (240, bytes.fromhex(ELFS[AMM][1])), (272, tag("statement")), (304, tag("environment"))]),
        base + 1_000_000_000)
    committed = tag("commitment") + tag("verdict")
    award = b"\x04" + bytes(4) + committed + word(86400)
    awarded = replace(bounty, data=fields(bounty.data, [
        (8, b"\x02"), (336, tag("winner")), (368, committed)]))
    initial = [checker, config, bounty, winner]
    yield case("award", MARKET, award, initial, [checker, config, awarded, winner])
    yield case("stale-expiry", MARKET, award[:-8] + word(86399), initial, error=10)
    yield case("wrong-checker", MARKET, award, [replace(checker, name="other"), *initial[1:]], error=5)
    yield case("index-outside-round", MARKET, award[:1] + struct.pack("<I", 1) + award[5:], initial, error=12)

    def release(gross, keep):
        b = replace(awarded, funds=base + gross)
        if keep:
            b = replace(b, data=fields(b.data, [(448, word(1)), (456, word(gross))]))
            paid = replace(b, funds=base, data=fields(b.data, [(8, b"\x04"), (456, word(0))]))
        else:
            paid = replace(b, funds=0, data=bytes(464))
        cut = gross // 20
        return case(f"pay-{gross}-{'receipt' if keep else 'close'}", MARKET, b"\x06",
                    [b, winner, fee, sponsor],
                    [paid, replace(winner, funds=winner.funds + gross - cut),
                     replace(fee, funds=fee.funds + cut),
                     replace(sponsor, funds=sponsor.funds + (0 if keep else base))])
    for gross in (19, 20, 21, 1_000_000_000, 1_052_631_578):
        yield release(gross, False)
    yield release(1_000_000_019, True)
    yield case("wrong-winner", MARKET, b"\x06", [awarded, Account("other"), fee, sponsor], error=7)
    yield case("wrong-fee", MARKET, b"\x06", [awarded, winner, Account("other"), sponsor], error=7)
    yield case("before-award", MARKET, b"\x06", [bounty, winner, fee, sponsor], error=2)
    waiting = replace(awarded, data=fields(awarded.data, [(200, word(172800))]))
    yield case("before-window", MARKET, b"\x06", [waiting, winner, fee, sponsor], error=4)


def amm():
    # Fair Launch calls Lock with the initial position and no vesting.
    holder = Account("holder", signer=True, writable=False)
    pool = Account("pool", address(AMM), fields(bytes(1024), [
        (0, b"LEANAMM2"), (16, tag("mint-a")), (48, tag("mint-b")),
        (80, tag("vault-a")), (112, tag("vault-b")), (144, tag("authority")),
        (176, word(4_000_000)), (184, word(1_000_000)), (208, word(2_000_000)),
        (288, word(10_000_000)), (384, word(1))]))
    pos = Account("position", address(AMM), fields(bytes(320), [
        (0, b"LEANPOS2"), (8, tag("pool")), (40, tag("nft")), (72, word(2_000_000))]))
    nft = Account("owner-token", address(SPL), fields(bytes(165), [
        (0, tag("nft")), (32, tag("holder")), (64, word(1)), (108, b"\x01")]), writable=False)
    before = [holder, pool, pos, nft]

    def lock(amount):
        return b"\x05" + word(amount) + bytes(40)
    for amount in (1, 2_000_000):
        after = [holder, replace(pool, data=fields(pool.data, [(216, word(amount))])),
                 replace(pos, data=fields(pos.data, [(72, word(2_000_000 - amount)), (80, word(amount))])), nft]
        yield case(f"lock-{amount}", AMM, lock(amount), before, after)
    yield case("lock-over-limit", AMM, lock(2_000_001), before, error=8)
    yield case("different-holder", AMM, lock(1), [replace(holder, name="other"), *before[1:]], error=3)
    yield case("wrong-position-pool", AMM, lock(1),
               [holder, replace(pool, name="other-pool"), pos, nft], error=2)


def write(out):
    out.mkdir(parents=True, exist_ok=True)
    lines = []
    for program, (file, digest) in ELFS.items():
        if sha256((ROOT / file).read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected ELF for {program}")
    for name, program, code, raw, expected in [*market(), *amm()]:
        (out / (name + ".in")).write_bytes(raw)
        (out / (name + ".out")).write_bytes(expected)
        lines.append(f"{name} {ELFS[program][0]} {code} {sha256(raw).hexdigest()} {sha256(expected).hexdigest()}\n")
    (out / "manifest").write_text("".join(lines), encoding="ascii")


if __name__ == "__main__":
    write(Path(sys.argv[1]))
