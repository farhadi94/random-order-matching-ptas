import MatchingPTAS.WeightPreparedHorizonSelector
import MatchingPTAS.WeightRouterEOFProbeCircuit
import MatchingPTAS.WeightRouterRegisters
import MatchingPTAS.WeightRouterFairReaders
import MatchingPTAS.WeightOriginalTableLimit

/- WeightRouterSelectorWires -/

/-! The Boolean outputs of the concrete horizon arithmetic, together
with the materialized horizon words. Their sizes track the actual
bounded gate programs rather than an arbitrary metering annotation. -/
namespace MatchingPTAS.UnknownLength.SelectorWires
open Resources Resources.Serial Resources.Serial.ProbeWires WeightBlocks Finset

def subtract {w:ℕ} (x y:Word w) :=flip y++add x (complement y).result true

@[simp] theorem subtract_len {w:ℕ} (x y:Word w) :
    (subtract x y).length=(difference x y).gates:=by simp [subtract,difference]

def divideBits {k:ℕ} (d:Word k) : {w:ℕ}→Word w→List Bool
  | _,.nil=>[]
  | _,.bit b xs=>divideBits d xs++subtract (Word.bit b (divide d xs).result.2) (widen d)

@[simp] theorem divide_len {w k:ℕ} (d:Word k) (x:Word w) :
    (divideBits d x).length=(divide d x).gates:=by
  induction x with |nil=>rfl |bit b xs ih=>simp [divideBits,divide,ih]

def muxBits (c:Bool) : {w:ℕ}→Word w→Word w→List Bool
  | _,.nil,.nil=>[]
  | _,.bit x xs,.bit y ys=>
    let nc:=(gNot c).result
    let a:=(gAnd c x).result
    let b:=(gAnd nc y).result
    [nc,a,b,(gOr a b).result]++muxBits c xs ys

@[simp] theorem mux_len {w:ℕ} (c:Bool) (x y:Word w) :(muxBits c x y).length=(muxWord c x y).gates:=by
  induction x with
  |nil=>cases y;rfl
  |bit x xs ih=>cases y with |bit y ys=>simp [muxBits,muxWord,muxBit,ih,gAnd,gOr,gNot];omega

def growth {w k:ℕ} (d:Word k) (x:Word w) :=
  let one:=fromNat w 1
  let sub:=difference x one
  let quo:=divide d sub.result.1
  subtract x one++divideBits d sub.result.1++add x quo.result.1 true

@[simp] theorem growth_len {w k:ℕ} (d:Word k) (x:Word w) :(growth d x).length=(horizonWord d x).gates:=by simp [growth,horizonWord,Nat.add_assoc]

def gridBits {k:ℕ} (w:ℕ) (d:Word k) :ℕ→List Bool
  | 0=>[]
  |j+1=>gridBits w d j++growth d (computeHorizon w d j).result

@[simp] theorem grid_len {k:ℕ} (w:ℕ) (d:Word k) (j:ℕ) :(gridBits w d j).length=(computeHorizon w d j).gates:=by
  induction j with |zero=>rfl |succ j ih=>simp [gridBits,computeHorizon,ih]

def scanBits {w v:ℕ} (get:ℕ→Word w) (count:Word w) :ℕ→ℕ→Word v→List Bool
  | 0,_,_=>[]
  |j+1,start,best=>
    let target:=get start
    let hit:=(difference count target).result.2
    let address:=fromNat v start
    subtract count target++muxBits hit address best++scanBits get count j (start+1) (muxWord hit address best).result

theorem scan_len {w v:ℕ} (get:ℕ→Word w) (count:Word w) (j start:ℕ) (best:Word v) (paid:ℕ) :
    paid+(scanBits get count j start best).length=(scanCompleted get count j start best paid).gates:=by
  induction j generalizing start best paid with
  |zero=>simp [scanBits,scanCompleted]
  |succ j ih=>
    simp only [scanBits,scanCompleted,List.length_append,subtract_len,mux_len,←ih]
    omega

def indexBitsTrace {w:ℕ} (count:Word w) (get:ℕ→Word w) (j v:ℕ) :=
  subtract (zero w) count++if (difference (zero w) count).result.2 then [] else scanBits get count j 0 (zero v)

theorem index_len {w:ℕ} (count:Word w) (get:ℕ→Word w) (j v:ℕ) :
    (indexBitsTrace count get j v).length=(horizonIndex count get j v).gates:=by
  dsimp only [indexBitsTrace,horizonIndex]
  split <;> simp only [List.length_append,subtract_len,List.length_nil,Nat.add_zero] <;>
    have h:=scan_len get count j 0 (zero v) 0 <;> omega

def selectorTape {k:ℕ} (w j v:ℕ) (d:Word k) (m:ℕ) :=
  let grid:=fun i=>computeHorizon w d i
  let lens:=(List.finRange j).flatMap fun i=>gridBits w d i.val
  let table:=(List.finRange j).flatMap fun i=>highBits (grid i.val).result
  let count:=fromNat w m
  let control:=indexBitsTrace count (fun i=>(grid i).result) j v
  lens++table++highBits count++control++highBits (horizonIndex count (fun i=>(grid i).result) j v).result

theorem selector_registers {k:ℕ} (w j v:ℕ) (d:Word k) (m:ℕ) :
    let grid:=fun i=>computeHorizon w d i
    let p:=horizonIndex (fromNat w m) (fun i=>(grid i).result) j v
    (selectorTape w j v d m).length=(∑i:Fin j,(grid i.val).gates)+j*w+w+p.gates+v ∧
    (selectorTape w j v d m).length≤(∑i:Fin j,(grid i.val).gates)+p.gates+(j+2)*(w+v+1):=by
  intro grid p
  have eq:(selectorTape w j v d m).length=(∑i:Fin j,(grid i.val).gates)+j*w+w+p.gates+v:=by
    dsimp only [selectorTape]
    simp only [List.length_append,List.length_flatMap,Function.comp_def,grid_len,high_length,index_len]
    simp only [←List.ofFn_eq_map,List.sum_ofFn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rfl
  exact ⟨eq,eq ▸ (by nlinarith only [Nat.zero_le (j*v),Nat.zero_le w,Nat.zero_le v,Nat.zero_le j])⟩

end MatchingPTAS.UnknownLength.SelectorWires

/- WeightRouterPreparedJobs -/

namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial UnknownLength Finset
variable {n d:ℕ}

def preparedIndex (j:ℕ) (pick:ℕ→Fin j) (w v k divisor budget:ℕ) (space:j≤2^v)
    (exact:∀m≤n*n,let grid:=fun i=>computeHorizon w (fromNat k divisor) i
      let p:=horizonIndex (fromNat w m) (fun i=>(grid i).result) j v
      val p.result=(pick m).val ∧
      (∑i:Fin j,(grid i.val).gates)+p.gates+(j+2)*(w+v+1)≤budget) :IndexReader n pick where
  width:=v
  room:=space
  eval:=fun m=>
    let grid:=fun i=>computeHorizon w (fromNat k divisor) i
    let p:=horizonIndex (fromNat w m) (fun i=>(grid i).result) j v
    ⟨p.result,(∑i:Fin j,(grid i.val).gates)+p.gates+(j+2)*(w+v+1)⟩
  work:=budget
  scratch:=budget
  correct:=exact

theorem prepared_index_scratch (j:ℕ) (pick:ℕ→Fin j) (w v k divisor budget:ℕ) (space:j≤2^v)
    (good:∀m≤n*n,let grid:=fun i=>computeHorizon w (fromNat k divisor) i
      let p:=horizonIndex (fromNat w m) (fun i=>(grid i).result) j v
      val p.result=(pick m).val ∧
      (∑i:Fin j,(grid i.val).gates)+p.gates+(j+2)*(w+v+1)≤budget) (m:ℕ) (room:m≤n*n) :
    let ix:=preparedIndex j pick w v k divisor budget space good
    (SelectorWires.selectorTape w j v (fromNat k divisor) m).length≤ ix.scratch :=
  (SelectorWires.selector_registers w j v (fromNat k divisor) m).2.trans (good m room).2

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open WeightBlocks Resources Resources.Serial UnknownLength Finset

private theorem source_polynomial {H:ℕ→ℕ} (bound:PolyCost H) :
    PolyCost (fun x=>selectionEnvelope (H x)+(selectionEnvelope (H x)+1+frameEnvelope (H x))):=by
  simp only [selectionEnvelope,frameEnvelope]
  polycost

private theorem public_word_polynomial (u Z d C E k c:ℕ) :
    PolyCost (fun x=>5+x+u+Z*x^d+C*x^E+C*x+k+c):=by polycost

theorem public_fair_jobs {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b) (I s e:ℕ) :
    ∃Z d L :ℕ,∃p:Polynomial ℕ,∀n h Q tries,0<n →
      let Λ:=logBudget n h
      let cut:=publicThreshold t I n (h+1) b (t.errorCount I)
      Nonempty (ReadyJob (fairEOFDecoder t hb I n h Q cut s e tries) (b^b) (Z*n*Λ^d) L (n*p.eval Λ) (n*p.eval Λ)):=by
  let W:=b^b
  let k:=(t.program I 0 scoreDen).K
  let f:=1+(1/(b:ℝ))/((W:ℕ):ℝ)
  have pos:1<b:=by omega
  have bpos:0<b:=by omega
  have wp:0<W:=Nat.pow_pos bpos
  have ratio:1<f:=by dsimp [f];apply lt_add_of_pos_right;positivity
  obtain ⟨Z,d,limits⟩:=original_table_limit pos t I
  obtain ⟨I₀,C,E,control⟩:=prepared_horizon_selector b pos
  obtain ⟨D,parameters⟩:=public_parameters b pos
  let c:=t.capacityFactor I+1
  let H:=fun x:ℕ=>5+x+indexBits W+Z*x^d+C*x^E+C*x+k+c
  let F:=fun x:ℕ=>selectionEnvelope (H x)+(selectionEnvelope (H x)+1+frameEnvelope (H x))
  have polynomial:PolyCost F:=source_polynomial (public_word_polynomial (indexBits W) Z d C E k c)
  obtain ⟨p,poly⟩:=polynomial
  refine ⟨Z,d,max e (max s t.decoder),p,?_⟩
  intro n h Q tries hn Λ cut
  let cap:=2*n*(W*b*level b n h)
  let short:=2*n*cut
  let j:=bankSize n f
  let a:=t.program I n scoreDen
  let high:=max short (2*k*t.capacity I n)
  let keys:=routedLimit b n
  have nj:1≤j:=Nat.succ_pos _
  have nk:1≤keys:=Nat.mul_pos (by omega) (Nat.succ_pos _)
  have total:keys*(cap+j*high)≤Z*n*Λ^d:=limits n h hn
  have base:cap+j*high≤Z*n*Λ^d:=(by simpa using Nat.mul_le_mul_right (cap+j*high) nk : cap+j*high≤keys*(cap+j*high)).trans total
  have hi:high≤j*high:=by simpa using Nat.mul_le_mul_right high nj
  have top:cap≤Z*n*Λ^d:=(Nat.le_add_right ..).trans base
  have inner:high≤Z*n*Λ^d:=hi.trans ((Nat.le_add_left ..).trans base)
  let X:=H Λ
  have Xbound: Z*Λ^d≤X ∧ C*Λ^E≤X ∧ C*Λ≤X ∧ Λ≤X ∧ k≤X ∧ c≤X ∧ indexBits W≤X ∧ 1≤X:=by dsimp [X,H];omega
  obtain ⟨zX,budgetX,dX,lX,kX,cX,weightX,positiveX⟩:=Xbound
  have row:Z*n*Λ^d≤n*X:=by apply le_trans (le_of_eq (by ring : Z*n*Λ^d=n*(Z*Λ^d)));exact Nat.mul_le_mul_left _ zX
  have hc:cap≤n*X:=top.trans row
  have sc:short≤n*X:=(le_max_left ..).trans (inner.trans row)
  have frame:t.capacity I n≤n*X:=(t.capacity_linear I n hn).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n cX)
  have square:n*n<2^(3*Λ):=(parameters n h hn).2.2.1
  let w:=I₀*Λ+I₀+3*Λ+3
  let i:=indexBits j
  have ⟨branches,_,bits,proof⟩:=control n h hn
  have room:j≤2^i:=(Nat.lt_pow_succ_log_self (b:=2) (by decide) _).le
  let ix:IndexReader n (selectedIndex n f ratio):=preparedIndex j _ w i (b*W+2) (b*W) (C*Λ^E) room (proof ratio)
  let trace:IndexTrace ix:=⟨fun m=>SelectorWires.selectorTape w j i (fromNat (b*W+2) (b*W)) m,
    fun m valid=>prepared_index_scratch j _ w i (b*W+2) (b*W) (C*Λ^E) room (proof ratio) m valid⟩
  let job:=fairJobs t hb I n h Q cut s e tries Λ ratio ix trace
  have leaf:=bounded_frame_reader hn kX frame lX weightX
  have small:=bounded_bank_reader hn square lX positiveX lX weightX sc positiveX positiveX (Nat.zero_le _) positiveX
    (show 0≤n*1 by omega) (show 1≤n*1 by omega)
  have ico:ix.width≤X:=bits.trans dX
  have fee:ix.work≤X:=budgetX
  have tmp:ix.scratch≤X:=budgetX
  let lev:=selectionEnvelope X+1+frameEnvelope X
  have low:shortWork n Λ W short≤n*lev ∧ shortSpace n Λ W short≤n*lev:=by
    exact ⟨small.1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)),small.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))⟩
  have deep:leafWork Λ W k (t.capacity I n)≤n*lev ∧ leafSpace Λ W k (t.capacity I n)≤n*lev:=
    ⟨leaf.1.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)),leaf.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))⟩
  have bound:=bounded_bank_reader hn square lX positiveX lX weightX hc (branches.trans dX) ico fee tmp
    (max_le low.1 deep.1) (max_le low.2 deep.2)
  have final:n*(selectionEnvelope X+lev)≤n*p.eval Λ:=Nat.mul_le_mul_left _ (poly Λ)
  have raw:max cap (max short (a.K*t.capacity I n))≤Z*n*Λ^d:=by
    apply max_le top;apply (le_trans _ inner);apply max_le_max_left
    change k*t.capacity I n≤2*k*t.capacity I n
    nlinarith only [Nat.zero_le (k*t.capacity I n)]
  exact ⟨job.widen raw le_rfl (bound.1.trans final) (bound.2.trans final)⟩

end MatchingPTAS.CausalCall
