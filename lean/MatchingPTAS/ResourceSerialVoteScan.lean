import MatchingPTAS.ResourceSerialVoteRate
import MatchingPTAS.ResourceCoinCompiler

/-! Execution of all same-label votes in their original order. The
supplied answer at a slot may depend on its two computed coin registers. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n v : ℕ} {τ : ℚ}

def votedCell (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B C u o : ℕ)
    (row : Fin a.K→Vertices n) (rates : Fin a.K→ℕ→ℚ) (rules : Vector (Option (Departure n)) a.K)
    (x : Record n) (answer : Fin a.K→ℕ→ℕ→Bool) (j : Fin a.K) (mask : Vector Bool a.K) :
    WithGates (Vector Bool a.K) :=
  match rules[j.val] with
  | none=>⟨mask,0⟩
  | some rule=>
    let permit:=permitGate a ids B C (row j) j mask x
    if permit.result then
      let pair:=readVoteRate ids (rates j) rule x.edge u o
      let yes:=answer j (val pair.result.1) (val pair.result.2)
      ⟨mask.set j.val yes,permit.gates+pair.gates⟩
    else ⟨mask,permit.gates⟩

def gateStep {A X : Type} (job : X→A→WithGates A) : List X→A→ℕ→WithGates A
  | [],a,spent=>⟨a,spent⟩
  | x::xs,a,spent=>let next:=job x a;gateStep job xs next.result (spent+next.gates)

theorem gate_step {A X : Type} (job : X→A→WithGates A) (xs : List X) (a : A) (spent bound : ℕ)
    (cost : ∀x∈xs,∀s,(job x s).gates≤bound) :
    (gateStep job xs a spent).result=xs.foldl (fun s x=>(job x s).result) a ∧
    (gateStep job xs a spent).gates≤spent+xs.length*bound := by
  induction xs generalizing a spent with
  | nil=>simp [gateStep]
  | cons x xs ih=>
    obtain ⟨eq,c⟩:=ih (job x a).result (spent+(job x a).gates)
      (fun j hj s=>cost j (List.mem_cons_of_mem _ hj) s)
    have one:=cost x List.mem_cons_self a
    exact ⟨eq,c.trans ((Nat.add_le_add_right (Nat.add_le_add_left one spent) _).trans_eq (by simp [Nat.succ_mul];omega))⟩

def conditionedVote (permit : Fin k→Vector Bool k→Record n→Bool) (rates : Fin k→ℕ→ℚ)
    (rules : Vector (Option (Departure n)) k) (x : Record n) (bits : Fin k→ℕ→ℕ→Bool)
    (mask : Vector Bool k) (j : Fin k) : Vector Bool k :=
  let p:=clippedChance (voteProbability permit rates rules x j mask)
  voteUpdate permit rules x j mask (bits j p.num.toNat p.den)

theorem voted_cell {cap B C u o : ℕ} (a : ProgramRecipe O I W τ) (ids : n≤2^v) (unit : Record n→ℕ)
    (colors : Vector (Finset (Fin n)) a.B) (row : Fin a.K→Vertices n) (x : Record n)
    (rules : Vector (Option (Departure n)) a.K) (answer : Fin a.K→ℕ→ℕ→Bool)
    (j : Fin a.K) (mask : Vector Bool a.K) (fit : recordBound B x)
    (cut : (row j).rows.toFinset=colors[(a.cut (coords j).1).val])
    (qn : (a.toll j).num.natAbs<2^C) (qd : (a.toll j).den<2^C)
    (frozen : ∀f,rules[j.val]=some f → f.stages<2^u ∧ (∀i : Fin n,f.stamp[i.val]<2^u) ∧
      let p:=clippedChance (suffixChance ((a.code (cap:=cap) unit).prefixRates j) f x.edge)
      p.num.toNat<2^o ∧ p.den<2^o) :
    let code:=a.code (cap:=cap) unit
    let cell:=votedCell a ids B C u o row code.prefixRates rules x answer j mask
    cell.result=conditionedVote (code.candidate colors) code.prefixRates rules x answer mask j ∧
      cell.gates≤a.K+2*(n*(3*v))+(10*C+6)*(B+C)+4+(2*(n*(3*v))+2*(2^((u+u)+u)*(4*o))) := by
  intro code cell
  obtain ⟨pe,pc⟩:=permit_gate (cap:=cap) a ids unit colors j (row j) cut mask x fit qn qd
  let permit:=code.candidate colors
  change _=permit j mask x at pe
  cases rule:rules[j.val] with
  | none=>simp [cell,votedCell,conditionedVote,voteUpdate,rule]
  | some f=>
    obtain ⟨stage,stamps,num,den⟩:=frozen f rule
    obtain ⟨vals,cost⟩:=read_vote_rate ids (code.prefixRates j) f x.edge u o stage stamps num den
    have nval:=congrArg Prod.fst vals
    have dval:=congrArg Prod.snd vals
    change val _=_ at nval dval
    cases seen:permit j mask x
    · simp [cell,votedCell,rule,pe,seen,conditionedVote,voteUpdate,←show permit=code.candidate colors from rfl]
      omega
    · simp only [cell,votedCell,pe,if_true,conditionedVote,voteProbability,voteUpdate,
        ←show permit=code.candidate colors from rfl,rule,seen,Option.isSome_some,Bool.true_and,if_true,nval,dval]
      exact ⟨trivial,Nat.add_le_add pc cost⟩

end MatchingPTAS.Resources.Serial
