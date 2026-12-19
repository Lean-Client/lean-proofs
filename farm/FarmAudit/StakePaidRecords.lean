import FarmAudit.StakePaidFrame
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

structure Outputs (x : Ledger) (after : SvmState) : Prop where
  last : after.readU64 (entry x.initial 0+200) = x.route.last x.initial
  farmLo : after.readU64 (entry x.initial 0+208) = x.route.low x.initial x.fraction
  farmHi : after.readU64 (entry x.initial 0+216) = x.route.high x.initial
  total : after.readU64 (entry x.initial 0+224) = farmTotal x.initial + deposit x.initial
  magic : after.readU64 (entry x.initial 1+88) = LeanFarms.posMagic
  key0_0 : after.readU64 (entry x.initial 1+96) = x.initial.readU64 (entry x.initial 0+8)
  key0_1 : after.readU64 (entry x.initial 1+104) = x.initial.readU64 (entry x.initial 0+16)
  key0_2 : after.readU64 (entry x.initial 1+112) = x.initial.readU64 (entry x.initial 0+24)
  key0_3 : after.readU64 (entry x.initial 1+120) = x.initial.readU64 (entry x.initial 0+32)
  key1_0 : after.readU64 (entry x.initial 1+128) = x.initial.readU64 (entry x.initial 2+8)
  key1_1 : after.readU64 (entry x.initial 1+136) = x.initial.readU64 (entry x.initial 2+16)
  key1_2 : after.readU64 (entry x.initial 1+144) = x.initial.readU64 (entry x.initial 2+24)
  key1_3 : after.readU64 (entry x.initial 1+152) = x.initial.readU64 (entry x.initial 2+32)
  amount : after.readU64 (entry x.initial 1+160) = previousAmount x.initial x.fresh + deposit x.initial
  markLo : after.readU64 (entry x.initial 1+168) = x.route.low x.initial x.fraction
  markHi : after.readU64 (entry x.initial 1+176) = x.route.high x.initial
  pending : after.readU64 (entry x.initial 1+184) = x.due

theorem paid_records (x : Ledger) (hm : Machine x.initial pid) (full : ∀ i < 8, Full x.initial i)
    (p : Paid pid c after x) : Outputs x after := by
  constructor
  · apply paid_word x hm full p 0 (by decide) 200 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 0 (by decide) 208 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 0 (by decide) 216 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 0 (by decide) 224 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 88 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 96 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 104 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 112 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 120 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 128 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 136 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 144 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 152 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 160 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 168 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 176 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl
  · apply paid_word x hm full p 1 (by decide) 184 (by decide)
    cases x with | mk s e k fresh z due => cases k <;> rfl

theorem Outputs.keys (h : Outputs x after) :
    Kit.bytesAt after.mem (entry x.initial 1+96) 32 = keyAt x.initial (entry x.initial 0) ∧
    Kit.bytesAt after.mem (entry x.initial 1+128) 32 = keyAt x.initial (entry x.initial 2) := by
  constructor
  · apply (key_eq_iff (s := after) (t := x.initial) (p := entry x.initial 1+96) (q := entry x.initial 0+8)).mp
    simp only [Kit.key,Prod.mk.injEq,UInt64.add_assoc,UInt64.reduceAdd]
    exact ⟨h.key0_0,h.key0_1,h.key0_2,h.key0_3⟩
  · apply (key_eq_iff (s := after) (t := x.initial) (p := entry x.initial 1+128) (q := entry x.initial 2+8)).mp
    simp only [Kit.key,Prod.mk.injEq,UInt64.add_assoc,UInt64.reduceAdd]
    exact ⟨h.key1_0,h.key1_1,h.key1_2,h.key1_3⟩

end FarmAudit.Guard.Staking
