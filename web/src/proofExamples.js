// Editable arithmetic models. Neither template assumes that the linked
// examples implement the program named by the person submitting the proof.
const source = "https://github.com/Lean-Client/lean-rattle/blob/d9db05979dbe443e50ad96aaa45c0f5a1b36365a";

export const proofExamples = [
  {
    id: "quota",
    label: "Quota transfer",
    title: "Quota transfers preserve the total and reject stale balances",
    description: `Model of two distinct version-1 accounts with unsigned 64-bit balances. The caller supplies both expected balances and the transfer amount. The model covers arithmetic and rejection conditions. It omits signatures, account decoding and the runtime's atomic writes.

Reference implementation in Rattle
${source}/backend/examples/quota.rt#L4-L13`,
    statement: `-- A rejected transfer produces no pair of new balances.
def transfer (src dst expectedSrc expectedDst amount : Nat) : Option (Nat × Nat) :=
  if src = expectedSrc ∧ dst = expectedDst ∧
     0 < amount ∧ amount ≤ src ∧ amount ≤ 18446744073709551615 - dst then
    some (src - amount, dst + amount)
  else none

def Bounty.Target : Prop :=
  ∀ src dst expectedSrc expectedDst amount : Nat,
    src ≤ 18446744073709551615 → dst ≤ 18446744073709551615 →
    match transfer src dst expectedSrc expectedDst amount with
    | none => src ≠ expectedSrc ∨ dst ≠ expectedDst ∨ amount = 0 ∨
              src < amount ∨ 18446744073709551615 < dst + amount
    | some (s, d) =>
      src = expectedSrc ∧ dst = expectedDst ∧ 0 < amount ∧
      s + amount = src ∧ d = dst + amount ∧
      s + d = src + dst ∧ d ≤ 18446744073709551615
`,
    solution: `import Bounty

theorem Solution.target : Bounty.Target := by
  intro src dst expectedSrc expectedDst amount hSrc hDst
  by_cases ok : src = expectedSrc ∧ dst = expectedDst ∧
      0 < amount ∧ amount ≤ src ∧ amount ≤ 18446744073709551615 - dst
  · rw [transfer, ite_eq_left ok]
    dsimp
    omega
  · rw [transfer, ite_eq_right ok]
    dsimp
    omega
`
  },
  {
    id: "vault",
    label: "Vault coverage",
    title: "Checked and widened vault calculations agree on rejection and surplus",
    description: `Model of one side of a pool. Both methods include reserves, LP fees and protocol fees. Checked addition rejects a sum outside the 64-bit range. The widened sum fits 128 bits for these inputs. The proof compares arithmetic models and omits instruction decoding, compiler output and actual token balances.

Reference implementations
Lean ${source}/lean/Main.lean#L184-L187
Rattle ${source}/kernels.rt#L171-L176`,
    statement: `-- Check for overflow after each addition, then compare the balance.
def checked (balance reserve lp protocol : Nat) : Option Nat :=
  if 18446744073709551615 < reserve + lp then none
  else if 18446744073709551615 < reserve + lp + protocol then none
  else if balance < reserve + lp + protocol then none
  else some (balance - (reserve + lp + protocol))

-- Sum in a wider type before comparing the balance.
def widened (balance reserve lp protocol : Nat) : Option Nat :=
  if balance < reserve + lp + protocol then none
  else some (balance - (reserve + lp + protocol))

def Bounty.Target : Prop :=
  ∀ balance reserve lp protocol : Nat,
    balance ≤ 18446744073709551615 → reserve ≤ 18446744073709551615 →
    lp ≤ 18446744073709551615 → protocol ≤ 18446744073709551615 →
    reserve + lp + protocol < 340282366920938463463374607431768211456 ∧
    checked balance reserve lp protocol = widened balance reserve lp protocol ∧
    match widened balance reserve lp protocol with
    | none => balance < reserve + lp + protocol
    | some surplus => surplus + reserve + lp + protocol = balance
`,
    solution: `import Bounty

theorem Solution.target : Bounty.Target := by
  intro balance reserve lp protocol hBalance hReserve hLp hProtocol
  refine ⟨by omega, ?_, ?_⟩
  · unfold checked widened
    split
    · rw [ite_eq_left (by omega)]
    · split
      · rw [ite_eq_left (by omega)]
      · rfl
  · by_cases short : balance < reserve + lp + protocol
    · simp [widened, short]
    · simp [widened, short]
      omega
`
  }
];
