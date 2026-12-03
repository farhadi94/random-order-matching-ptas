import MatchingPTAS.CausalOuterLottery
import MatchingPTAS.CausalTraceSamples

/-! A concrete pre-generated color vector partitioned into independent
outer blocks. In each block the local seed tapes precede its fair cut. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources
open scoped Classical

abbrev ColorBlock (n : ℕ) := List (Fin n → Bool) × (Fin n → Bool)

def draws {α : Type} : List (PMF α) → PMF (List α)
  | []=>PMF.pure []
  | q::qs=>q.bind fun a=>(draws qs).map (fun rest=>a::rest)

theorem draws_append {α : Type} (p q : List (PMF α)) :
    draws (p++q)=(draws p).bind (fun a=>(draws q).map (fun b=>a++b)) := by
  induction p with
  | nil=>simp only [List.nil_append,draws,PMF.pure_bind];exact (PMF.map_id _).symm
  | cons u p ih=>
    simp only [List.cons_append,draws,ih,PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

/-- In a pre-generated joint color tape, previous blocks may be exposed
first, then this exact seed/cut lottery, and only then all later blocks. -/
theorem draw_color_block (n : ℕ) (previous later : List ℕ) (T : ℕ) :
    draws ((previous++T::later).map (outerLottery n))=
    (draws (previous.map (outerLottery n))).bind (fun past=>(outerLottery n T).bind (fun now=>
      (draws (later.map (outerLottery n))).map (fun future=>past++now::future))) := by
  rw [List.map_append,draws_append,List.map_cons]
  simp only [draws,PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem outer_tape_length (n T : ℕ) (v : ColorBlock n) (hv : v∈(outerLottery n T).support) :
    v.1.length=T := by
  induction T generalizing v with
  | zero=>
    obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hv
    rfl
  | succ T ih=>
    obtain ⟨_,_,h⟩:=(PMF.mem_support_bind_iff _ _ _).mp hv
    obtain ⟨y,hy,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    simp [ih y hy]

abbrev ColorRow {O : ℕ} (time : Fin O → ℕ) := Sigma (fun o=>Fin (time o+1))
def colorCount {O : ℕ} (time : Fin O → ℕ) := Fintype.card (ColorRow time)
def colorSlot {O : ℕ} (time : Fin O → ℕ) (o : Fin O) (i : Fin (time o+1)) : Fin (colorCount time) :=
  Fintype.equivFin (ColorRow time) ⟨o,i⟩

def blockBit {n O : ℕ} (time : Fin O → ℕ) (draw : List (ColorBlock n)) (r : ColorRow time) :
    Fin n → Bool :=
  let d:=draw[r.1.val]?.getD ([],fun _=>false)
  if r.2.val<time r.1 then d.1[r.2.val]?.getD (fun _=>false) else d.2

def packColorRows {n O : ℕ} (time : Fin O → ℕ) (draw : List (ColorBlock n)) :
    Vector (Finset (Fin n)) (colorCount time) :=
  Vector.ofFn fun i=>boolSet (blockBit time draw ((Fintype.equivFin (ColorRow time)).symm i))

def physicalColors (n : ℕ) {O : ℕ} (time : Fin O → ℕ) : PMF (Vector (Finset (Fin n)) (colorCount time)) :=
  (draws (((List.finRange O).map time).map (outerLottery n))).map (packColorRows time)

theorem read_color (n : ℕ) {O : ℕ} (time : Fin O → ℕ) (draw : List (ColorBlock n))
    (o : Fin O) (i : Fin (time o+1)) :
    cutBit (packColorRows time draw) (colorSlot time o i)=blockBit time draw ⟨o,i⟩ := by
  funext v
  simp only [cutBit,packColorRows,Vector.getElem_ofFn,boolSet,mem_filter,mem_univ,true_and]
  change decide (blockBit time draw ((Fintype.equivFin (ColorRow time)).symm ((Fintype.equivFin (ColorRow time)) ⟨o,i⟩)) v=true)=_
  simp

theorem read_own_cut (n : ℕ) {O : ℕ} (time : Fin O → ℕ) (draw : List (ColorBlock n))
    (o : Fin O) (t : ColorBlock n) (here : draw[o.val]?=some t) :
    cutBit (packColorRows time draw) (colorSlot time o (Fin.last (time o)))=t.2 := by
  rw [read_color]
  simp [blockBit,here]

theorem read_own_seed (n : ℕ) {O : ℕ} (time : Fin O → ℕ) (draw : List (ColorBlock n))
    (o : Fin O) (t : ColorBlock n) (here : draw[o.val]?=some t) (length : t.1.length=time o) :
    ((List.finRange (time o)).map (fun i=>cutBit (packColorRows time draw) (colorSlot time o i.castSucc)))=t.1 := by
  apply List.ext_getElem
  · simp [length]
  · intro j hj hk
    simp only [List.getElem_map,List.getElem_finRange,read_color,blockBit,Fin.val_castSucc,Fin.is_lt,if_true,here,Option.getD_some]
    simp [List.getElem?_eq_getElem hk]

end MatchingPTAS.CausalCall
