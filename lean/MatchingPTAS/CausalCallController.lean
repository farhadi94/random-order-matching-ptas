import MatchingPTAS.CausalCallTape
import MatchingPTAS.CausalCallReplay
import MatchingPTAS.ResourceFrozenRules

/-! Interfaces to the controller's per-record vote masks and in-memory
replay procedure. Earlier boxes may have started at different times:
their past tags are read from the physical records that were retained. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration UnknownLength
open scoped Classical
variable {n k cap m : ℕ} {S X A : Type*}

def chronological (μ : X → PMF A) (step : X→S→A→S) : List X → S → PMF S
  | [],s => PMF.pure s
  | x::xs,s => (μ x).bind (fun t=>chronological μ step xs (step x s t))

theorem chronological_fold (μ : X→PMF A) (step : X→S→A→S) (xs : List X) (p : PMF S) :
    xs.foldl (fun prior x=>prior.bind (fun s=>(μ x).map (step x s))) p=
      p.bind (chronological μ step xs) := by
  induction xs generalizing p with
  | nil => simp [chronological,PMF.bind_pure]
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,PMF.bind_bind,PMF.bind_map,Function.comp_def,chronological]

theorem chronological_indices (μ : X→PMF A) (step : X→S→A→S) (xs : List X) (s : S) :
    chronological μ step xs s =
      sequential (fun i : Fin xs.length=>μ xs[i.val]) (fun i=>step xs[i.val]) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [chronological,List.length_cons,sequential]
    exact congrArg ((μ x).bind) (funext fun t=>ih _)

private theorem follow_list (xs : List X) (code : X→Fin m) (u : Fin m→A) (step : X→S→A→S) (s : S) :
    follow (fun i : Fin xs.length=>u (code xs[i.val])) (fun i=>step xs[i.val]) s =
      xs.foldl (fun st x=>step x st (u (code x))) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- The whole finite state transition, with arbitrary state-dependent actions,
can read its independent input-indexed private tokens on arrival. -/
theorem chronological_table [Fintype A] (xs : List X) (code : X→Fin m)
    (ids : Function.Injective (fun i : Fin xs.length=>code xs[i.val]))
    (μ : Fin m→PMF A) (step : X→S→A→S) (s out : S) :
    ((chronological (fun x=>μ (code x)) step xs s) out).toReal=
      productMean μ (fun t=>if xs.foldl (fun s x=>step x s (t (code x))) s=out then (1:ℝ) else 0) := by
  let indices : Fin xs.length ↪ Fin m := ⟨_,ids⟩
  rw [chronological_indices]
  have obs := lazy_original_table μ indices (fun i s a=>step xs[i.val] s a) s out
  change ((sequential (fun i : Fin xs.length=>μ (code xs[i.val])) (fun i=>step xs[i.val]) s) out).toReal =
        productMean μ (fun t=>if follow (fun i : Fin xs.length=>t (code xs[i.val])) (fun i=>step xs[i.val]) s=out then 1 else 0) at obs
  simpa only [follow_list] using obs

theorem encoded_rows (xs : List (Record n)) (code : Edge n ↪ Fin m)
    (unique : (xs.map Record.edge).Nodup) : Function.Injective (fun i : Fin xs.length=>code xs[i.val].edge) := by
  intro i j he
  have h := code.injective he
  have ij := unique.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)
  exact Fin.ext (ij.mp (by simpa using h))

/-- Every atom of the physical replay list has the distribution obtained
by exposing independent marks on the original edge labels. The callback
prepends hits, as the time-ordered implementation does. -/
theorem replay_table (p : ℚ) (xs : List (Record n)) (code : Edge n ↪ Fin m)
    (unique : (xs.map Record.edge).Nodup) (out : List (Record n)) :
    ((replayCoins p xs) out).toReal=productMean (fun _ : Fin m=>coin p) (fun table =>
      if follow (fun i : Fin xs.length=>table (code xs[i.val].edge))
        (fun i s yes=>if yes then xs[i.val]::s else s) []=out then (1:ℝ) else 0) := by
  have eq := chronological_fold (fun _ : Record n=>coin p)
    (fun x (s : List (Record n)) (yes : Bool)=>if yes then x::s else s) xs (PMF.pure [])
  rw [PMF.pure_bind,chronological_indices] at eq
  let labels : Fin xs.length ↪ Fin m := ⟨_,encoded_rows xs code unique⟩
  calc
    _ = ((sequential (fun i : Fin xs.length=>coin p)
      (fun i (s : List (Record n)) (yes : Bool)=>if yes then xs[i.val]::s else s) []) out).toReal :=
        congrArg (fun a : PMF (List (Record n))=>(a out).toReal) eq
    _ = _ := by
      rw [lazy_original_table (fun _ =>coin p) labels
          (fun i (s : List (Record n)) (yes : Bool)=>if yes then xs[i.val]::s else s) [] out]
      congr 1
      funext table
      by_cases h : follow (fun i : Fin xs.length=>table (code xs[i.val].edge))
        (fun i (s : List (Record n)) (yes : Bool)=>if yes then xs[i.val]::s else s) []=out <;>
        simp [labels,h]

private theorem replay_follow (xs : List (Record n)) (code : Edge n ↪ Fin m) (table : Fin m→Bool)
    (initial : List (Record n)) :
    follow (fun i : Fin xs.length=>table (code xs[i.val].edge))
      (fun i s yes=>if yes then xs[i.val]::s else s) initial=
      (xs.filter (fun x=>table (code x.edge))).reverse++initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    cases hx : table (code x.edge) <;> simp [follow,hx,ih,List.append_assoc]

theorem replay_atom (p : ℚ) (xs : List (Record n)) (code : Edge n ↪ Fin m)
    (unique : (xs.map Record.edge).Nodup) (out : List (Record n)) :
    ((replayCoins p xs) out).toReal=productMean (fun _ : Fin m=>coin p) (fun table =>
       if (xs.filter (fun x=>table (code x.edge))).reverse=out then (1:ℝ) else 0) := by
  simpa only [replay_follow,List.append_nil] using replay_table p xs code unique out

/-- The virtual singleton is only a way to reuse the physical graph
coupling: its past records are exactly the selected entries of sourceRows,
and its future predicate may use the complete frozen vote mask. -/
def maskRows (b : Vector (Box (Record n) cap) k)
    (reference : Vector Bool k→Record n→Bool) : List (Record n) :=
  (sourceRows b).filter (fun x=>reference (knownTags b x) x)

def maskBank (rows : List (Record n)) : Bank n 1 rows.length :=
  fun _=>.live rows (by simp)

theorem mask_retained (rows : List (Record n)) :
    (retained (maskBank rows)).toFinset=rows.toFinset := by
  ext x;rw [retained_mem];simp [maskBank,Box.rows]

theorem mask_reference (b : Vector (Box (Record n) cap) k)
    (reference : Vector Bool k→Record n→Bool) (future : Record n→Vector Bool k) (U : Finset (Record n)) :
    referenceRecords (maskBank (maskRows b reference))
      (fun (_ : Fin 1) x=>reference (future x) x) U =
      (maskRows b reference).toFinset ∪ U.filter (fun x=>reference (future x) x) := by
  unfold referenceRecords
  rw [mask_retained]
  ext x;simp [acceptIn,future_hit]

end MatchingPTAS.CausalCall
