import MatchingPTAS.CausalCallLayout

/-! Exact on-demand vote-table coupling for the concrete controller within
one fixed physical time window. Each original input label occurs at most
once. Prices, censors, arrays and box contents may change during the window. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration
open scoped Classical
variable {n k cap b m : ℕ}

local instance maskFintype (a : ℕ) : Fintype (Vector Bool a) :=
  Fintype.ofInjective (fun (v : Vector Bool a) (j : Fin a)=>v[j.val])
    (fun _ _ eq=>Vector.ext (fun i hi=>congrFun eq ⟨i,hi⟩))

theorem freeze_fields (code : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (bits : Vector Bool k) (x : Record n) :
    (applyPhysical code w s bits x).colors=s.colors ∧ (applyPhysical code w s bits x).policies=s.policies := by
  cases w with
  | none=>exact ⟨rfl,rfl⟩
  | some w=>cases w <;> simp [applyPhysical];split <;> simp

def readWindow (code : CopyCode n k cap b) (w : Option (Window k)) :
    List (Record n) → Frame n k cap b → PMF (Frame n k cap b)
  | [],s=>PMF.pure s
  | x::xs,s=>(offerWindow code w s x).bind (readWindow code w xs)

theorem window_read (code : CopyCode n k cap b) (w : Option (Window k)) (xs : List (Record n))
    (start s : Frame n k cap b) (colors : s.colors=start.colors) (policies : s.policies=start.policies) :
    readWindow code w xs s=chronological (voteSet (code.candidate start.colors) code.prefixRates start.policies)
      (fun x s bits=>applyPhysical code w s bits x) xs s := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    rw [readWindow,offerWindow,PMF.bind_map,chronological,colors,policies]
    congr 1
    funext bits
    have h:=freeze_fields code w s bits x
    exact ih _ (h.1.trans colors) (h.2.trans policies)

theorem window_table (code : CopyCode n k cap b) (w : Option (Window k)) (xs : List (Record n))
    (start out : Frame n k cap b) (ids : Edge n ↪ Fin m) (unique : (xs.map Record.edge).Nodup)
    (laws : Fin m→PMF (Vector Bool k))
    (actual : ∀x∈xs,laws (ids x.edge)=voteSet (code.candidate start.colors) code.prefixRates start.policies x) :
    ((readWindow code w xs start) out).toReal=productMean laws (fun tickets=>
      if xs.foldl (fun s x=>applyPhysical code w s (tickets (ids x.edge)) x) start=out then (1:ℝ) else 0) := by
  have same (q : List (Record n)) (sub : ∀x∈q,x∈xs) (s : Frame n k cap b) :
      chronological (voteSet (code.candidate start.colors) code.prefixRates start.policies)
        (fun x s b=>applyPhysical code w s b x) q s =
      chronological (fun x=>laws (ids x.edge)) (fun x s b=>applyPhysical code w s b x) q s := by
    induction q generalizing s with
    | nil=>rfl
    | cons x q ih=>
      simp only [chronological,←actual x (sub x (List.mem_cons_self))]
      congr 1;funext v;exact ih (fun y hy=>sub _ (List.mem_cons_of_mem _ hy)) _
  rw [window_read code w xs start start rfl rfl,same xs (fun _ h=>h)]
  exact chronological_table xs (fun x=>ids x.edge) (encoded_rows xs ids unique) laws _ _ _

end MatchingPTAS.CausalCall
