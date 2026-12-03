import MatchingPTAS.WeightRouterEOFNavigation
import MatchingPTAS.WeightRouterEOFRecovery

/-! The control loop prices the region address and rewrites the incumbent in
the physical row positions on each successful local replacement. -/
namespace MatchingPTAS.Resources.Serial
open Improvement ProbeWires Finset WeightBlocks
variable {n v:ℕ}

def activeEdges (xs:List (Edge n)) (mask:List Bool) := (readMask xs mask).toFinset

private theorem active_edges (xs:List (Edge n)) (s:Finset (Edge n)) (sub:s⊆xs.toFinset):
    activeEdges xs (xs.map (fun e=>decide (e∈s)))=s := by
  have read:=read_mask xs (fun e=>decide (e∈s)) []
  rw [List.append_nil] at read
  ext e
  simp only [activeEdges,read,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun t=>⟨List.mem_toFinset.mp (sub t),t⟩⟩

def applyRegion {m} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u:ℕ)
    (xs:List (Edge n)) (E M:Finset (Edge n)) (s:Finset (Fin n)) :=
  let inside:=insideRows ids E s
  let small:=localSolve ids bank unit u inside.result
  let pass:=installPass ids xs M s (edgeArray small.result)
  let bits:=pass.map WithGates.result
  (⟨activeEdges xs bits,inside.gates+small.gates+(pass.map WithGates.gates).sum⟩:WithGates (Finset (Edge n)))

def spliceCost (m v L:ℕ) :=m*(L*(3*v)+L^2*(6*v)+3)

theorem apply_region {m} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (xs:List (Edge n)) (mcap:xs.length≤m) (M:Finset (Edge n)) (old:M⊆xs.toFinset)
    (s:Finset (Fin n)) (region:s.card≤L) (weights:∀e,retainedWeight bank unit e≤W) (fit:L^2*W<2^u) :
    let E:=xs.toFinset
    let h:=applyRegion ids bank unit u xs E M s
    h.result=(gainRows ids bank unit u E M s).result ∧ h.result⊆E ∧
    h.gates≤tapeMemory L m v u+spliceCost m v L := by
  intro E h
  let inside:=insideRows ids E s
  let small:=localSolve ids bank unit u inside.result
  obtain ⟨localSub,_,_,sz,found,fin,_,_⟩:=domain_registers ids bank unit u L E M old s region
  change small.result⊆inside.result at found
  have lens:(edgeArray small.result).length≤L^2:=by rw [length_edgeArray];exact (card_le_card found).trans (by simpa only [length_edgeArray] using sz)
  let z:=M.filter (fun d=>d.lo∉s)∪small.result
  have name:(edgeArray small.result).toFinset=small.result:=by ext e;simp
  have post:z⊆E:=union_subset ((filter_subset ..).trans old) (found.trans localSub)
  have track:=install_pass ids xs M s (edgeArray small.result) L region lens
  rw [name] at track
  have st:h.result=z:=by change activeEdges xs _=z;rw [track.1];exact active_edges xs z post
  have ec:E.card≤m:=(List.toFinset_card_le _).trans mcap
  have bulk:=(flat_tapes ids bank unit u W L E M s region ec ((card_le_card old).trans ec) weights fit).2
  rw [install_len (M:=M)] at bulk
  refine ⟨st,st ▸ post,?_⟩
  exact Nat.add_le_add bulk (track.2.trans (Nat.mul_le_mul_right _ mcap))

def trackedLoop {m} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u L:ℕ)
    (xs:List (Edge n)) : ℕ→Finset (Edge n)→ℕ→WithGates (Finset (Edge n))
  | 0,M,paid=>⟨M,paid⟩
  | k+1,M,paid=>
    let h:=enumeratedSeek ids bank unit u L xs.toFinset M
    match h.result with
    |none=>⟨M,paid+h.gates⟩
    |some s=>let z:=applyRegion ids bank unit u xs xs.toFinset M s
             trackedLoop ids bank unit u L xs k z.result (paid+h.gates+z.gates)

def iterationWork (n m v u L:ℕ) :=
  ((n+1)^L+1)*(addressWork v L+tapeMemory L m v u)+spliceCost m v L

theorem tracked_loop {m} (ids:n≤2^v) (bank:Bank n 1 m) (unit:Record n→ℕ) (u W L:ℕ)
    (xs:List (Edge n)) (mcap:xs.length≤m) (fuel:ℕ) (M:Finset (Edge n)) (old:M⊆xs.toFinset) (spent:ℕ)
    (weights:∀e,retainedWeight bank unit e≤W) (fit:L^2*W<2^u) :
    let z:=trackedLoop ids bank unit u L xs fuel M spent
    z.result=(solveArchive ids bank unit u L xs.toFinset fuel M 0).result ∧
    z.gates≤spent+fuel*iterationWork n m v u L := by
  intro z
  let E:=xs.toFinset
  have ec:E.card≤m:=(List.toFinset_card_le _).trans mcap
  have go (i:ℕ) (M:Finset (Edge n)) (sub:M⊆E) (paid:ℕ) :
      let r:=trackedLoop ids bank unit u L xs i M paid
      r.result=fastDecode E (retainedWeight bank unit) L i M ∧
      r.gates≤paid+i*iterationWork n m v u L:=by
    induction i generalizing M paid with
    |zero=>exact ⟨rfl,by simp [trackedLoop]⟩
    |succ i ih=>
      let h:=enumeratedSeek ids bank unit u L E M
      have nav:=enumerated_seek ids bank unit u W L E M ec sub weights fit
      have fin: h.result=fastFind E M (retainedWeight bank unit) L:=nav.1.trans (seek_spec ids bank unit u W L m E M ec ((card_le_card sub).trans ec) weights fit).1
      have budget:(n+1)^L*(addressWork v L+tapeMemory L m v u)+addressWork v L+
          (tapeMemory L m v u+spliceCost m v L)=iterationWork n m v u L:=by
        unfold iterationWork;ring
      cases hit:h.result with
      |none=>
        have empty: fastFind E M (retainedWeight bank unit) L=none:=fin.symm.trans hit
        simp only [trackedLoop,show (enumeratedSeek ids bank unit u L xs.toFinset M).result=none from hit,fastDecode,empty,true_and]
        have use:h.gates ≤ iterationWork n m v u L:=nav.2.trans (by rw [←budget];exact Nat.le_add_right ..)
        apply Nat.add_le_add_left
        exact use.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
      |some s=>
        have got:fastFind E M (retainedWeight bank unit) L=some s:=fin.symm.trans hit
        have original:findRegion E M (retainedWeight bank unit) L=some s:=(fastFind_eq ..).symm.trans got
        have region:=(findRegion_spec E M (retainedWeight bank unit) L).1 s original
        let y:=applyRegion ids bank unit u xs E M s
        have assign:=apply_region ids bank unit u W L xs mcap M sub s region.2 weights fit
        have exactY:y.result=fastInstall E M (retainedWeight bank unit) s:=assign.1.trans (gain_rows ids bank unit u W L m E M s region.2 ec weights fit).1
        have below:h.gates+y.gates ≤ iterationWork n m v u L:=(Nat.add_le_add nav.2 assign.2.2).trans_eq budget
        obtain ⟨eq,price⟩:=ih y.result assign.2.1 (paid+h.gates+y.gates)
        simp only [trackedLoop,show (enumeratedSeek ids bank unit u L xs.toFinset M).result=some s from hit,fastDecode,got]
        refine ⟨eq.trans (congrArg (fastDecode E (retainedWeight bank unit) L i) exactY),?_⟩
        apply price.trans
        rw [Nat.succ_mul];omega
  have certified:=go fuel M old spent
  have exactOut:=(solve_archive ids bank unit u W L m E M ec old fuel 0 weights fit).1
  exact ⟨certified.1.trans exactOut.symm,certified.2⟩

end MatchingPTAS.Resources.Serial
