import MatchingPTAS.ResourceFairRow
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite public randomness with exactly the physical outer lottery law -/
namespace MatchingPTAS.Resources
open CausalCall

def outerBlockTree (n : ℕ) : (t : ℕ)→CoinPlan (ColorBlock n) (n*(t+1))
  | 0=>((vertexBits n).mapPlan (fun cut=>([],cut))).liftTo (by simp)
  | t+1=>((vertexBits n).thenPlan (fun seed=>(outerBlockTree n t).mapPlan (fun tail=>(seed::tail.1,tail.2)))).liftTo
    (by rw [Nat.mul_succ n (t+1)])

theorem outerBlockLaw (n t : ℕ) : (outerBlockTree n t).law=outerLottery n t := by
  induction t with
  | zero=>simp only [outerBlockTree,CoinPlan.law_lift,CoinPlan.law_mapPlan,vertex_law,outerLottery]
  | succ t ih=>simp only [outerBlockTree,CoinPlan.law_lift,CoinPlan.law_then,CoinPlan.law_mapPlan,ih,vertex_law,outerLottery]

theorem outerBlockWidth (n t w : ℕ) (positive : 0<w) : (outerBlockTree n t).widthBound w := by
  induction t with
  | zero=>
    simp only [outerBlockTree,CoinPlan.width_lift_iff]
    exact CoinPlan.width_map _ _ (vertex_width n w positive)
  | succ t ih=>
    simp only [outerBlockTree,CoinPlan.width_lift_iff]
    exact CoinPlan.width_then _ _ (vertex_width n w positive) (fun _=>CoinPlan.width_map _ _ ih)

def colorWork (n : ℕ) (times : List ℕ) := (times.map (fun t=>n*(t+1))).sum

def lotteryTree (n : ℕ) : (xs : List ℕ)→CoinPlan (List (ColorBlock n)) (colorWork n xs)
  | []=>.done []
  | t::ts=>((outerBlockTree n t).thenPlan (fun h=>(lotteryTree n ts).mapPlan (List.cons h))).liftTo
    (by change colorWork n ts+n*(t+1)≤n*(t+1)+colorWork n ts;omega)

theorem lottery_law (n : ℕ) (times : List ℕ) : (lotteryTree n times).law=draws (times.map (outerLottery n)) := by
  induction times with
  | nil=>rfl
  | cons t ts ih=>simp only [lotteryTree,CoinPlan.law_lift,CoinPlan.law_then,CoinPlan.law_mapPlan,
      outerBlockLaw,ih,List.map_cons,draws]

theorem lottery_width (n w : ℕ) (times : List ℕ) (positive : 0<w) : (lotteryTree n times).widthBound w := by
  induction times with
  | nil=>trivial
  | cons t ts ih=>
    simp only [lotteryTree,CoinPlan.width_lift_iff]
    exact CoinPlan.width_then _ _ (outerBlockWidth n t w positive) (fun _=>CoinPlan.width_map _ _ ih)

theorem color_work_count (n : ℕ) {O : ℕ} (time : Fin O→ℕ) :
    colorWork n ((List.finRange O).map time)=colorCount time*n := by
  have size : colorCount time=∑j,(time j+1) := by simp [colorCount,ColorRow,Fintype.card_sigma]
  rw [size,Finset.sum_mul]
  simp only [colorWork,List.map_map,←Fin.sum_univ_def,Function.comp_def]
  exact Finset.sum_congr rfl (fun j _=>Nat.mul_comm ..)

/-- The slot-index table is public and fixed independently of n and the input. -/
def storeOuterRows (n : ℕ) {O b : ℕ} (time : Fin O→ℕ) (positions : Vector (Fin O×ℕ) b) (draw : List (ColorBlock n)) :
    Vector (Finset (Fin n)) b :=
  Vector.ofFn fun j=>
    let p:=positions[j.val]
    let row:=draw[p.1.val]?.getD ([],fun _=>false)
    let bit:=if p.2<time p.1 then row.1[p.2]?.getD (fun _=>false) else row.2
    (Finset.univ : Finset (Fin n)).filter (fun v=>bit v=true)

noncomputable def outerRowSlots {O : ℕ} (time : Fin O→ℕ) : Vector (Fin O×ℕ) (colorCount time) :=
  Vector.ofFn (fun i=>let v:=(Fintype.equivFin (ColorRow time)).symm i;(v.1,v.2.val))

theorem storeOuterRows_spec (n : ℕ) {O : ℕ} (time : Fin O→ℕ) (draw : List (ColorBlock n)) :
    storeOuterRows n time (outerRowSlots time) draw=packColorRows time draw := by
  have bool_eq (f : Fin n→Bool) : (Finset.univ : Finset (Fin n)).filter (fun v=>f v=true)=CausalCall.boolSet f := by
    ext v;simp [CausalCall.boolSet]
  apply Vector.ext;intro i hi
  simp only [storeOuterRows,outerRowSlots,packColorRows,Vector.getElem_ofFn]
  exact bool_eq _

def packedColorTree (n : ℕ) {O : ℕ} (time : Fin O→ℕ) (index : Vector (Fin O×ℕ) (colorCount time)) :
    CoinPlan (Vector (Finset (Fin n)) (colorCount time)) (colorCount time*n) :=
  ((lotteryTree n ((List.finRange O).map time)).mapPlan (storeOuterRows n time index)).liftTo (color_work_count n time).le

theorem packed_color_law (n : ℕ) {O : ℕ} (time : Fin O→ℕ) :
    (packedColorTree n time (outerRowSlots time)).law=physicalColors n time := by
  simp only [packedColorTree,CoinPlan.law_lift,CoinPlan.law_mapPlan,lottery_law,physicalColors]
  congr 1;funext draw;exact storeOuterRows_spec _ _ _

theorem packed_color_width (n w : ℕ) {O : ℕ} (time : Fin O→ℕ) (index : Vector (Fin O×ℕ) (colorCount time))
    (pos : 0<w) : (packedColorTree n time index).widthBound w := by
  simp only [packedColorTree,CoinPlan.width_lift_iff]
  exact CoinPlan.width_map _ _ (lottery_width n w _ pos)

end MatchingPTAS.Resources
