import MatchingPTAS.ResourceSerialCallback
import MatchingPTAS.ResourceScratchPool

namespace MatchingPTAS.Resources.Serial
open Improvement

private theorem held_seed {n} (es : List (Edge n)) (wt : Edge n→ℕ) (L : ℕ)
    (colors : List (Fin n→Bool)) (M : Finset (Edge n)) (h:M⊆es.toFinset) :
    finiteOutput es wt L M colors⊆es.toFinset := by
  induction colors generalizing M with
  | nil=>exact h
  | cons c cs ih=>
    apply ih
    intro e he
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp he)).1

def callbackRows {n k cap b v} (ids : n≤2^v) (r : TestRecipe k b) (B u z : ℕ)
    (s : Frame n k cap b) (j : Fin k) (unit : Record n→ℕ) (T : Finset (Edge n)) :=
  let rows:=workRows s.scratch[j.val]
  let f:=trimBits ids T z r.newCutoff
  let t:=selectOld ids B r s.censors s.boxes rows f.1
  let o:=trimBits ids t.1 z r.oldCutoff
  let colors:=r.seedBits.map (fun j=>s.colors[j.val])
  let seed:=seedRun ids (fun j : Fin k=>s.boxes[j.val]) unit (edgeArray o.1) r.seedLimit u z colors ∅ 0
  let gr:=projectionBits ids s.colors[r.cut.val] f.1 seed.result
  [T,f.1,t.1,o.1,seed.result,gr.1]

theorem callback_mask_sources {n k cap b v} (ids : n≤2^v) (r : TestRecipe k b) (B u z D W : ℕ)
    (s : Frame n k cap b) (j : Fin k) (unit : Record n→ℕ) (T : Finset (Edge n)) (held:T⊆(pool s).toFinset)
    (sz:T.card≤D) (df:D<2^z) (nv:n<2^z) (newF:r.newCutoff+1<2^z) (oldF:r.oldCutoff+1<2^z) (seedF:r.seedLimit+1<2^z)
    (rows : ∀e∈workRows s.scratch[j.val],recordBound B e)
    (bank : ∀j : Fin k,∀e∈s.boxes[j.val].rows,recordBound B e)
    (wt : ∀e,retainedWeight (fun j : Fin k=>s.boxes[j.val]) unit e≤W) (fw:D*W<2^u) :
    ∀G∈callbackRows ids r B u z s j unit T,G⊆T ∧ G⊆(pool s).toFinset := by
  let f:=trimBits ids T z r.newCutoff
  let t:=selectOld ids B r s.censors s.boxes (workRows s.scratch[j.val]) f.1
  let o:=trimBits ids t.1 z r.oldCutoff
  let colors:=r.seedBits.map (fun j=>s.colors[j.val])
  let seed:=seedRun ids (fun j : Fin k=>s.boxes[j.val]) unit (edgeArray o.1) r.seedLimit u z colors ∅ 0
  let gr:=projectionBits ids s.colors[r.cut.val] f.1 seed.result
  have ff:f.1⊆T:=by rw [show f.1=_ from (trim_bits ids T z r.newCutoff (sz.trans_lt df) newF).1];apply Finset.filter_subset
  have tf:t.1⊆f.1:=by rw [show t.1=_ from (select_old ids r s.censors s.boxes _ f.1 rows bank).1];apply physicalOld_subset
  have ts: t.1.card≤D:=(Finset.card_le_card (tf.trans ff)).trans sz
  have ot:o.1⊆t.1:=by rw [show o.1=_ from (trim_bits ids t.1 z r.oldCutoff (ts.trans_lt df) oldF).1];apply Finset.filter_subset
  have os:o.1.card≤D:=(Finset.card_le_card ot).trans ts
  have ss:seed.result⊆o.1:=by
    rw [show seed.result=_ from (seed_run ids (fun j : Fin k=>s.boxes[j.val]) unit (edgeArray o.1) r.seedLimit u z W D colors ∅ 0
      (by simpa using os) (by simp) nv seedF wt fw).1]
    have arr:(edgeArray o.1).toFinset=o.1:=by ext; simp
    simpa only [arr] using held_seed (edgeArray o.1) (retainedWeight (fun j : Fin k=>s.boxes[j.val]) unit) r.seedLimit
      (colors.map (fun c x=>decide (x∈c))) ∅ (Finset.empty_subset _)
  have gg: gr.1⊆f.1:=by rw [show gr.1=_ from (projection_bits ids s.colors[r.cut.val] f.1 seed.result).1];apply Finset.filter_subset
  intro G hg
  have contained:G⊆T:=by
    change G∈[T,f.1,t.1,o.1,seed.result,gr.1] at hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ h=>h
    · exact ff
    · exact tf.trans ff
    · exact ot.trans (tf.trans ff)
    · exact ss.trans (ot.trans (tf.trans ff))
    · exact gg.trans ff
  exact ⟨contained,contained.trans held⟩

end MatchingPTAS.Resources.Serial
