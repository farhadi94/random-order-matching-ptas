import MatchingPTAS.ResourceSerialRegion
import MatchingPTAS.ResourceKnownController
/-! # Region-search controller and all comparisons of the EOF decoder
Region and mask numbers are ordinary bounded cursors. Every tested region
is charged by its actual costed edge-row and matching comparison routine.
All local installs source their chosen edges from the physically held archive. -/
namespace MatchingPTAS.Resources.Serial
open Improvement

def firstHit {N} (predicate : Fin N→WithGates Bool) (j : ℕ) (hj : j≤N) (spent : ℕ) :
    WithGates (Option (Fin N)) :=
  match j with
  | 0=>⟨none,spent⟩
  | j+1=>
    let e:=predicate ⟨j,hj⟩
    if e.result then ⟨some ⟨j,hj⟩,spent+e.gates⟩ else firstHit predicate j (by omega) (spent+e.gates)

theorem first_hit {N} (f : Fin N→WithGates Bool) (B : ℕ) (work : ∀i,(f i).gates≤B) (j : ℕ) (hj : j≤N) (spent : ℕ) :
    (firstHit f j hj spent).result=firstPassing (fun i=>(f i).result) j hj ∧
    (firstHit f j hj spent).gates≤spent+j*B := by
  induction j generalizing spent with
  | zero=>simp [firstHit,firstPassing]
  | succ j ih=>
    let i:Fin N:=⟨j,hj⟩
    have one:=work i
    cases e:(f i).result
    · have rest:=ih (by omega) (spent+(f i).gates)
      simp only [firstHit,firstPassing,show (f ⟨j,hj⟩).result=false from e,Bool.false_eq_true,↓reduceIte]
      exact ⟨rest.1,rest.2.trans (by rw [Nat.add_mul,one_mul];omega)⟩
    · simp only [firstHit,firstPassing,show (f ⟨j,hj⟩).result=true from e,↓reduceIte,true_and]
      change spent+(f i).gates≤_;rw [Nat.add_mul,one_mul];omega

def seek {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u L : ℕ) (B M : Finset (Edge n)) :=
  let hit:=firstHit (fun z=>regionCheck ids bank unit u B M (region n L z)) ((n+1)^L) le_rfl 0
  WithGates.mk (hit.result.map (region n L)) hit.gates

theorem seek_spec {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W L H : ℕ) (B M : Finset (Edge n)) (bc : B.card≤H) (mc : M.card≤H)
    (weights : ∀e,retainedWeight bank unit e≤W) (fits : L^2*W<2^u) :
    (seek ids bank unit u L B M).result=fastFind B M (retainedWeight bank unit) L ∧
    (seek ids bank unit u L B M).gates≤(n+1)^L*probeGates n k cap v u L H := by
  let f:=fun z=>regionCheck ids bank unit u B M (region n L z)
  have all (z : Fin ((n+1)^L)):= region_check ids bank unit u W L H B M (region n L z) (region_le ..) bc mc weights fits
  obtain ⟨val,c⟩:=first_hit f _ (fun i=>(all i).2) ((n+1)^L) le_rfl 0
  have eq : (fun z=>(f z).result)=(fun z=>checkRegion B M (retainedWeight bank unit) (region n L z)):=funext (fun z=>(all z).1)
  rw [eq] at val
  exact ⟨congrArg (Option.map (region n L)) val,by simpa [seek,f] using c⟩

/-- The current best matching is physically spliced on a reported region.
The finite optimum is recomputed here so that the answer coincides with the
literal decoder, without requiring an auxiliary witness cache. -/
def gainRows {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u : ℕ) (B M : Finset (Edge n)) (s : Finset (Fin n)) :=
  let a:=insideRows ids B s
  let cut:=localSolve ids bank unit u a.result
  WithGates.mk ((M.filter (fun e=>e.lo∉s)) ∪ cut.result) (a.gates+cut.gates)

theorem gain_rows {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W L H : ℕ) (B M : Finset (Edge n)) (s : Finset (Fin n)) (regionSize : s.card≤L)
    (bc : B.card≤H) (weights : ∀e,retainedWeight bank unit e≤W) (fits : L^2*W<2^u) :
    (gainRows ids bank unit u B M s).result=fastInstall B M (retainedWeight bank unit) s ∧
    (gainRows ids bank unit u B M s).gates≤probeGates n k cap v u L H := by
  let a:=insideRows ids B s
  obtain ⟨eq,c⟩:=inside_rows ids B s
  change a.result=_ at eq
  have small : a.result.card≤L^2:=by rw [eq];exact (induced_card ..).trans (Nat.pow_le_pow_left regionSize _)
  obtain ⟨out,co⟩:=local_search ids bank unit u W a.result weights ((Nat.mul_le_mul_right _ small).trans_lt fits)
  change (localSolve ids bank unit u a.result).result=_ at out
  change (localSolve ids bank unit u a.result).gates≤_ at co
  have inc:=c.trans (Nat.mul_le_mul_right _ bc)
  have bound : maskGates k cap u v a.result.card≤maskGates k cap u v (L^2):=by unfold maskGates;gcongr
  have rest:=co.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small) bound)
  refine ⟨?_,?_⟩
  · change _ ∪ (localSolve ids bank unit u a.result).result=_
    rw [out,eq];rfl
  · change a.gates+(localSolve ids bank unit u a.result).gates≤_
    change a.gates≤_ at inc
    have twice:=Nat.mul_le_mul_right (2*(n*(3*v))+1) (show H≤2*H by omega)
    apply (Nat.add_le_add (inc.trans twice) rest).trans;unfold probeGates;omega

def solveArchive {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u L : ℕ) (B : Finset (Edge n)) : ℕ→Finset (Edge n)→ℕ→WithGates (Finset (Edge n))
  | 0,M,spent=>⟨M,spent⟩
  | fuel+1,M,spent=>
    let test:=seek ids bank unit u L B M
    match test.result with
    | none=>⟨M,spent+test.gates⟩
    | some s=>
      let y:=gainRows ids bank unit u B M s
      solveArchive ids bank unit u L B fuel y.result (spent+test.gates+y.gates)

theorem solve_archive {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W L H : ℕ) (B M : Finset (Edge n)) (bc : B.card≤H) (sub : M⊆B) (fuel spent : ℕ)
    (weights : ∀e,retainedWeight bank unit e≤W) (fits : L^2*W<2^u) :
    (solveArchive ids bank unit u L B fuel M spent).result=fastDecode B (retainedWeight bank unit) L fuel M ∧
    (solveArchive ids bank unit u L B fuel M spent).gates≤spent+fuel*(((n+1)^L+1)*probeGates n k cap v u L H) := by
  induction fuel generalizing M spent with
  | zero=>simp [solveArchive,fastDecode]
  | succ fuel ih=>
    let test:=seek ids bank unit u L B M
    obtain ⟨val,cost⟩:=seek_spec ids bank unit u W L H B M bc ((Finset.card_le_card sub).trans bc) weights fits
    change test.result=_ at val;change test.gates≤_ at cost
    cases e:test.result with
    | none=>
      have weq : fastFind B M (retainedWeight bank unit) L=none:=val.symm.trans e
      simp only [solveArchive,fastDecode,show (seek ids bank unit u L B M).result=none from e,weq]
      refine ⟨trivial,?_⟩
      change spent+test.gates≤_
      have one:=Nat.mul_le_mul_right (probeGates n k cap v u L H) (show (n+1)^L≤(n+1)^L+1 by omega)
      exact Nat.add_le_add_left (cost.trans (one.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)))) spent
    | some s=>
      have found : findRegion B M (retainedWeight bank unit) L=some s:=by rw [←fastFind_eq,←val,e]
      have bounded:=(findRegion_spec B M (retainedWeight bank unit) L).1 s found
      let y:=gainRows ids bank unit u B M s
      obtain ⟨out,steps⟩:=gain_rows ids bank unit u W L H B M s bounded.2 bc weights fits
      change y.result=_ at out;change y.gates≤_ at steps
      have inside : y.result⊆B:=by
        rw [out];apply Finset.union_subset
        · exact (Finset.filter_subset ..).trans sub
        · rw [fastOpt_eq];exact (localOpt_spec _ _).1.1.trans (Finset.filter_subset ..)
      obtain ⟨result,work⟩:=ih y.result inside (spent+test.gates+y.gates)
      have weq: fastFind B M (retainedWeight bank unit) L=some s:=val.symm.trans e
      simp only [solveArchive,fastDecode,show (seek ids bank unit u L B M).result=some s from e,weq]
      refine ⟨?_,work.trans ?_⟩
      · rw [result,out]
      · rw [show (fuel+1)*(((n+1)^L+1)*probeGates n k cap v u L H)=
            fuel*(((n+1)^L+1)*probeGates n k cap v u L H)+((n+1)^L*probeGates n k cap v u L H+probeGates n k cap v u L H) by ring]
        omega

end MatchingPTAS.Resources.Serial
