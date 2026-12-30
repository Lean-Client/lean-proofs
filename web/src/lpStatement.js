// Canonical LP v1 statement. No author-controlled Lean fragments, file names,
// metadata or proof titles. The worker generates Bounty.Built from program.so.
import {key,isKey,hex,sha256} from "./market.js";
import {FIRST} from "./firstVault.js";
import {checkPackage} from "./pkg.js";
import {makePackage} from "./sponsor.js";
import {NETS} from "./launch.js";
import {NATIVE_AMM} from "./launchverify.js";

const enc=s=>new TextEncoder().encode(s);
const bytes=k=>"[ "+Array.from(key(k)).join(", ")+" ]";
const feeClaim=(venue)=>venue===NATIVE_AMM ? {data:[4,0,0],count:13,owner:0} :
  {data:[180,38,154,17,133,33,162,211],count:15,owner:10};

// For every finite prefix, including a prefix before a later fault. A caller
// may supply arbitrary input, initial registers and handler responses. No
// administrator or instruction selector is exempt from this obligation.
function target(recipient,venue,fees){
  const f=feeClaim(venue);
  return `import Bounty.Built
import Kit.Pda

namespace Bounty
open Spec LeanSVM

def recipient : ByteArray := ⟨#[${Array.from(key(recipient)).join(", ")}]⟩

inductive Prefix : Mach → Prop where
  | entry (m : Mach) : m.pc = Built.prog.entry → m.frames = [] → Prefix m
  | more {m n : Mach} : Prefix m → step Built.prog.insns m = .running n → Prefix n

def invocation (m : Mach) : CpiInvocation :=
  decodeCpiInvocation m.env.mem (m.reg 1) (m.reg 2) (m.reg 3) (m.reg 4) (m.reg 5)
${fees?`
def feeOnly (m : Mach) : Prop :=
  let mem := m.env.mem
  let ix := invocation m
  let metas := Kit.decodeMetas mem ix.metasPtr ix.metasLen.toNat
  (Kit.bytesAt mem ix.progKeyPtr 32).data.toList = ${bytes(venue)} ∧
  ix.dataLen = ${f.data.length} ∧ (Kit.bytesAt mem ix.dataPtr ${f.data.length}).data.toList = [${f.data.join(", ")}] ∧
  ix.metasLen = ${f.count} ∧
  (∀ i a, metas[i]? = some a → Kit.bytesAt mem a.keyPtr 32 = recipient → i = ${f.owner}) ∧
  (∀ i a, metas[i]? = some a → a.isSigner = true → i = ${f.owner})
`:""}
-- Under the Solana signer rule the PDA cannot sign externally. Every direct
-- request to sign for it must satisfy this policy, even on privileged paths.
def Target : Prop :=
  ∀ m : Mach, Prefix m →
    Built.prog.insns.getD m.pc .bad = .syscall 0xa22b9c85 →
    recipient ∉ Kit.signerKeys m.env.mem (invocation m)${fees?" ∨ feeOnly m":""}

end Bounty
`;
}

// This reusable proof only works when *all* decoded instructions pass the
// check. Programs with CPI need a real reachability proof from their authors.
const solution=`import Bounty

open Spec
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem noInvoke :
    Built.prog.insns.all (fun ins => decide (ins ≠ .syscall 0xa22b9c85)) = true := by
  rw [Built.prog_insns]
  decide +kernel

theorem Solution.target : Bounty.Target := by
  intro m _ call
  rw [Array.getD_eq_getD_getElem?] at call
  by_cases h : m.pc < Built.prog.insns.size
  · rw [Array.getElem?_eq_getElem h] at call
    have ok := Array.all_eq_true.mp noInvoke m.pc h
    exact False.elim ((of_decide_eq_true ok) call)
  · simp [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at call
`;

export async function lpStatement(context,policy,archive=false) {
  const {program,recipient,sale,launch,mint,venue,binary,model}=context;
  if(!["fees","no-sign"].includes(policy)||![NATIVE_AMM,NETS.mainnet.damm].includes(venue)||
    ![program,recipient,sale,launch,mint].every(x=>typeof x==="string"&&x.length<=44&&isKey(x))||
    !(binary instanceof Uint8Array)||model?.version!==3)throw Error("Unsupported LP target.");
  const fees=policy==="fees";
  const title="Fair Launch LP v1 · "+(fees?"Fee calls only":"No LP signer requests");
  const description=[
    "Mainnet Fair Launch "+sale,"Launch program "+launch,"Token mint "+mint,
    "LP controller "+program,"LP authority "+recipient,"Venue "+venue,
    "Venue deployment "+context.venueSlot+" / "+context.venueHash,
    "Full ProgramData payload SHA-256 "+hex(sha256(binary)),
    "For every execution prefix in the pinned sBPF model, the program "+
      (fees?"may request this PDA signature only on the specified direct venue fee instruction.":"cannot request this PDA as a CPI signer."),
    "Assumes the runtime, loader, PDA signer rules, token and venue behavior. Does not prove settlement, current custody, fee destinations, venue upgrades or pool solvency."
  ].join("\n");
  const statement=target(recipient,venue,fees);
  const meta={version:1,env:FIRST.environment,cluster:"mainnet-beta",program};
  const pkg=await checkPackage([["Bounty.lean",statement],["README.md","# "+title+"\n\n"+description+"\n"],
    ["bounty.json",JSON.stringify(meta,null,2)+"\n"],["program.so",binary]]
    .map(([path,data])=>({path,data:typeof data==="string"?enc(data):data})));
  return {program,recipient,policy,statementHash:pkg.statementHash,buildHash:pkg.buildHash,statement,description,
    solution:model.noCpi?solution:null,...(archive?{archive:await makePackage(program,title,description,statement,null,{binary})}:{})};
}
