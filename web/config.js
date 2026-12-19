// Where the page reads from: the backend (server/, on Railway once deployed), an index. What a wallet signs is built
// from the anchors pinned below (the market, the farm programs) and the nodes the page asks directly, not from it.
window.LPM = {
  site: "https://proofs.leanclient.app",
  api: "https://leanclient.app",
  cluster: "mainnet-beta",
  // the published record log begins here (unix time): the watchdog checks the Awards from then on. The devnet
  // config's Awards before it were made by test runs against a local backend.
  watchFrom: 1796872600,
  // The market the page moves funds through, by cluster: its program, its config and the $LEAN mint, pinned here, in
  // the site's own file, not taken from the backend (which could name another program, config or mint). Every
  // transaction the page builds uses these and what it reads from the chain itself. null: not deployed there, and
  // the pages send nothing. (The earlier market programs are not pinned: the page builds nothing for their
  // bounties; the crank releases and refunds them.)
  markets: {
    devnet: null,
    "mainnet-beta": { program: "AE7m5Xh5aSFEBLsxV2Jukm87yswsC7QnNAt8iSvLkJEj", config: "FoLVhzvueKk3xpR9VbmbfhmkVwzEYwh1Y17s11ADEPVW", mint: "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111" },
  },
  // The reference farm's programs, by cluster: the one in force and the superseded ones whose positions still claim
  // and exit; `token2022`: the program takes Token-2022 mints. Pinned here like the market: the farm page builds
  // Open, Stake, Claim and Exit for these programs only, from accounts it reads from the `verify` nodes below.
  farms: {
    "mainnet-beta": { program: "3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x", superseded: [], token2022: true },
    devnet: { program: "39VjbTbcV2BHxkvPRyJJDcTSADiZ2ehhgVqy8Ruc9vKM", superseded: ["8nsfjAc2C9Ar7joqwqrSMvoXPMsr1McuxucbNfXHq8w2", "GYHtKD4fzYYdVFyHjSFApeF9zFa9zuiJsAdHoJNoZXWb"], token2022: true },
  },
  // The fair-presale launch programs (lean-launch), by cluster and venue: v5 and separate capped programs for native Lean AMM v2, the legacy Lean AMM copy,
  // Raydium CPMM and Meteora DAMM v2, { program, build (sha256 of the deployed .so) }; null: none. Pinned here like the
  // market: the pages build Announce, Contribute, Claim, Refund, Reclaim, TeamClaim and Finalize for these programs only.
  // `build`, `size`: the SHA-256 and length of the build's .so (lean-launch build/SHA256SUMS): F2, read by the pages; on
  // mainnet they build nothing for a program that is not frozen and of exactly these bytes (followed by zeros).
  // v5 (the pool and LP terms), deployed 2026-12-11 on both clusters (lean-launch DEPLOY.md §4.9 and devnet.json:
  // --final, each dump equal to its build) with their frozen lookup tables. The v4 mainnet programs (3n692Frk…,
  // AYfyDUMD…, 3mYWY2kg…) stay on chain unused: mainnet uses v5 or the separate capped family.
  launches: {
    "mainnet-beta": { pump:true, amm: { program: "FgaGBnR2mw3Yjqifmb78JXBpDXHH2FkxbCxutHBdx44N", build: "9b2d5ff0a40747543fd9380296e3cb45cded508f801785404eb10b2d1b8d17c0", size: 61504 },
      cpmm: { program: "Hg6wmthzWZcsZAK2iq4kRSxYxVKLpyCgQGsfhbd3XLgd", build: "be58b16362b15034f0a4074f912dc78ea515f6b10da5941ce5bcb5a7f761f4cd", size: 66944 },
      damm: { program: "C6ajA8V37cYSuDwxaiegExSAZ5CZNghs2ToXQwDLYFsj", build: "e3b35b3a75470bad4724b370adc174881e33608768071b57c24c6e1085ef3028", size: 64224 },
      scheduled: {
        extendedQuote: {
          ammV2Fees: { program: "3c9LT6hB32ddjXBZTsYM5rRKK2A3s7YCTCz8VtDYYtKU", build: "d0c0f8e2a937703f5e1c68cf9cdc689ad15446193b297606da568227333aa70f", size: 79960 },
        },
        quote: {
          ammV2Fees: { program: "CFwz4jvPshhhRHYw2ZjcKHyis9k3kwtypdqUAWhuBgES", build: "54a5628930b59959b21204234c38114f6fc9aea1d5cf5afbd30b6efe5aa8fb2d", size: 94744 },
          cpmm: { program: "5XiJXq8mK4BEfEwg5RwFi2TgbA1XSAMbFntVpTxMHmAo", build: "ded626580f07ea3eff74798aeee2f20738b9bb144d2b054b00fd46de4dcadbad", size: 72432 },
          damm: { program: "88gNoDFRZaEYUuif8oXqbeAF8gxtNgQBqwyMSZvwNZFn", build: "527fc7e5faf35244b9c3a8a64fb73ab2b04bdc1d24c4b83697aac880c56d1e46", size: 68400 },
          dlmm: { program: "4YKAW6raRYzvARoMnQJYatactzJza19CfQadfmgijKTp", build: "1033d87626b58e1769748b05db63de5a0e5e0ab6bc1aa15319721d7bba8ff17a", size: 86864 },
        },
        instant: {
          ammV2Fees: { program: "FpnV6qn7CRAUhQc4Fg5mQD3yUMQtfFF12tQz1FUuynuy", build: "5008caa5e73f05018e5a2cb1e5b13c0fd2cefebcb3bf5c0e1f7fde661f97f843", size: 77616 },
          cpmm: { program: "GxWQ4FTw6kgvrz159aeK3MEf7wHmUPyn3WEp2ffZTG6C", build: "38daa7bbbdf05eb03a0e77e26af07223b46fd7863b7141fb0eee5b2df696525e", size: 71704 },
          damm: { program: "5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq", build: "7932bffd0748c69e1a39a0348690b999986f8455687b3d9998437777e7720792", size: 69032 },
          dlmm: { program: "ArnRnxywPpBsQSKDJK2qZ7R9N4ejL7A3aASnNGfPwnAQ", build: "3098ca71c5d702f66bacfc8527719fa830aaedb9b47464d22b61625c8391fee4", size: 87424 },
        },
        split: {
          ammV2Fees: { program: "EzainJbdmVDDM7Kryf9NY9BBBP3By43Xs3XQM4tBxdsh", build: "bafdd7c826ed4e4a8aa73ce58c2d8417d4b9c6c56c5fcc17d020dcc6ee00c9c7", size: 76752 },
          cpmm: { program: "37AZS8wv4YfvnLSbNXwwsNJqSzPfT9ce5nQD67TgH15Z", build: "48eafdeba55f4baa10dbba9812592e39928b6f66c802fcd9e5e57d0ded55ad91", size: 70824 },
          damm: { program: "9NEgTJH6AD3deyLiWstiSPJ81whV5FArjpXXmkV83fbs", build: "2e1c6ebdf14be80d924cc9d1a64f765898ba0b77d45dd5bee89496a3b53661ab", size: 68152 },
          dlmm: { program: "BWLiF79J2z9xPyeeqwW9nuC6pytSEJ6goCcT8idsVw9B", build: "0ec9812486d73573197095799195bbd874b574c5d07047c4c7e771d3bb2f17b4", size: 86528 },
        },
        dlmm: { program: "67zSVtU5rhNDFMgDqFxuUeLHsdKMmLW5hbTZoPVi9jwt", build: "6d3cb26869fc27d7d7daca7e596ea0df5aca7175260b3eb3ec2511aa37f3608e", size: 101144 },
        ammV2: { program: "GCck9xGUuG2ywejB7KAcP6uxtosDe5rnJKw6vJyS8JaF", build: "1f11983aca1dd5f5f9d6f37895419a503fbc12471bc2a3bd6c1ad9d36f618de8", size: 72304 },
        ammV2Fees: { program: "9B4bhHEJaPpV1YQNfuR7SrXN3TweugAso1t95wR8TXKH", build: "51942d54e228dd26d8830c1903dcfc020640e790e160e7f380a2d62233c2ea61", size: 71192, configurableFees: true },
        amm: { program: "AAkKydMUJ2yYQ2dp2Tog4rjFzFVUokvDeZCBgZC2XHBM", build: "6a4b47d2820abeea3ad229e418f13f42ee68df11d352df5f53a3d73c788869a1", size: 68184 },
        cpmm: { program: "Dux8qZcmKKnuwZ2Jkvo9Q11Qzm9HLVopgmUzUiqDGX87", build: "0e456244dccd0d51b3e2b385d8ebb920374b8a0e597d46ec4db1678fed324869", size: 73888 },
        damm: { program: "72djvBXHUyKVocCWVBXY1FXheruWignF3tUD9NDVyWcV", build: "d65ff14b37ccc002ac1ed3fb8e376147219cf84aaf64ea97c4b9cfcb15099886", size: 70904 },
        capped: {
          ammV2: { program: "5yWdcV6zERowB67UScWYwjSuv5UxXunZKccfEgHHuLi9", build: "d06101af759c6aac282c214008d7aee7d1f8f2d49d662a50d6a8ed6b22412a5b", size: 69040 },
          ammV2Fees: { program: "CcTZirMgNUhuwqC8Z8MjUB1LiW6v7cgrUNym9mGvLuyP", build: "33ab5cf42363ced85e0eb4e3f955463edf531f8361429c9340b8fc8c1f636319", size: 73112, configurableFees: true },
          amm: { program: "H8dEFBTsKrrSBcxUwi41XUKaMnm4DYvmTsinxtRX6xZe", build: "aad54598bc4e766a93839184bb20fd17e164a8265afa4aaf3075a9177886006f", size: 64920 },
          cpmm: { program: "8KDmVqCoA5XdPvr47KvAuLNkKk5mBjAQ7PCrYRj5aas9", build: "0fd66b9bcf3ed6696673fe08049dc58bee0ef71ab86020d2655fdf32acf98c72", size: 70608 },
          damm: { program: "2VVacvTkd2up2KryCvdzcv4PVgnVgqnF3ZFvYukR94Y7", build: "3da2c7c3598d4760effdd5653644944b4a3f4c7977033a0c2e9accf43d9696cd", size: 67640 },
        },
      },
      capped: {
        amm: { program: "3dpY9YvXzBcJSJyd5WVVZTuGb62JAx8jrzeEXh5gjzsx", build: "4500ff8db0573a0e400fae2961ec4a8f567feaf654e575e2c5ec48ee94200f8d", size: 60400 },
        cpmm: { program: "8tuBuzJUJmZJoio3ABmb72hK3BqtiVwoVkZbaADjWQZk", build: "64651b932f30a23f2447896231bee2390c4799eb3d0ba567e6789e09cbae1ce7", size: 65832 },
        damm: { program: "DgQE5a31dfH57LTQhQQqRSfbTtoeCdmGPw3cWPXBiQL7", build: "16b0e03636eb113a8cf503b1703a6be7e1db602994b1401fef5f64ba158bfe38", size: 63120 },
      },
      alt: "zUuxR62oX9oAEewDyX8ZgkwCcWsBt5o4hZR5Ch9BXqR" },
    devnet: { amm: { program: "BWrehXKKiqkMo3hdeBRZG5Y6ycDyd6br5H6myBzftsdz", build: "ac2e621a4843436d7ad00ab425aa34920f7609a54e38a5ecd7c6b37ed70df169", size: 68064 },
      cpmm: { program: "13uzgVZ3NRvEVkLjioR7aVtPSaQ6Gz5PFfGLc6K53bz", build: "98660f977b7efa73e5ef32f90ce4878a082d77e3ccf9fed4dd7dddb0570d029c", size: 73768 },
      damm: { program: "MtzDSP86sqUBHzSFayUE23MG6PfgoGYYE2ZvgF9v5dK", build: "3ac3e9919a1332a0fbc4e9e6bad98574e91eaef79cc072d545582ba398d41014", size: 70784 },
      alt: "5au8bW9zybU2DE9W1t4BLMKcdypJirRWbcUrh6o2exkR" },
  },

  // Nodes the page asks directly (not through the backend's relay) before it builds a transaction or calls a vault
  // canonical. All are asked; at least `verifyMin` must answer and all that answer must give the same bytes. On
  // mainnet two is the least, whatever is written here. These are public endpoints that answer a browser today
  // (2026-12-10; OnFinality was dropped for answering 429 to every request; leorpc on 2026-12-11 for refusing browsers). Mainnet's second node is the owner's own (Helius): `__MAINNET_RPC__` is replaced in the deploy export only (scripts/deploy-site.sh), never committed.
  verify: {
    devnet: ["https://api.devnet.solana.com", "https://devnet.rpcpool.com"],
    "mainnet-beta": ["__MAINNET_RPC__", "https://solana-rpc.publicnode.com"],
  },
  verifyMin: { devnet: 1, "mainnet-beta": 2 },
};
