import MatchingPTAS.WeightRouterEOFMeasured
import MatchingPTAS.WeightRetainedLabels

/-! Compare the actual merged endpoint arrays against the original rational
records retained with their identifiers. Neither the graph weight function
nor an a priori precision bound is an input to the computation. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial UnknownLength
variable {n b v:ℕ}

def widthField (r:Record n):PowerRow:=⟨indexBits (rowBits r),fromNat _ (rowBits r)⟩
def savedPrecision : List (Record n)→WithGates PowerRow
  | []=>⟨⟨1,fromNat 1 1⟩,0⟩
  | x::xs=>
    let lower:=savedPrecision xs
    let top:=takeMax lower.result (widthField x)
    ⟨top.result,lower.gates+top.gates⟩

theorem saved_precision (rows:List (Record n)) (B:ℕ) (fit:∀x∈rows,recordBound B x) :
    let z:=savedPrecision rows
    1≤val z.result.word ∧ (∀x∈rows,rowBits x≤val z.result.word) ∧
      val z.result.word≤B+1 ∧ z.result.width≤B+2 ∧ z.gates≤rows.length*(10*(B+2)) := by
  induction rows with
  |nil=>simp [savedPrecision,fromNat_val _ _ (by decide : 1<2^1)]
  |cons x xs ih=>
    obtain ⟨p,all,m,w,c⟩:=ih (fun y hy=>fit y (List.mem_cons_of_mem _ hy))
    have take:=take_max (savedPrecision xs).result (widthField x)
    have actual:val (widthField x).word=rowBits x:=fromNat_val _ _ (Nat.lt_pow_succ_log_self (b:=2) (by decide) _)
    have small:=row_bits_le B x (fit _ List.mem_cons_self)
    have header:(widthField x).width≤B+2:=by
      change Nat.log 2 (rowBits x)+1≤_;have bound:=Nat.log_le_self 2 (rowBits x);omega
    rw [actual] at take
    have narrow:=max_le w header
    refine ⟨p.trans (take.1 ▸ le_max_left ..),?_,take.1 ▸ max_le m (by omega),take.2.1 ▸ narrow,?_⟩
    · intro y h
      rcases List.mem_cons.mp h with rfl|h
      · exact take.1 ▸ le_max_right ..
      · exact take.1 ▸ (all y h).trans (le_max_left ..)
    · change (savedPrecision xs).gates+(takeMax _ _).gates≤_
      rw [take.2.2,List.length_cons,Nat.succ_mul (n:=xs.length) (m:=10*(B+2))];exact Nat.add_le_add c (Nat.mul_le_mul_left _ narrow)

def originalWords (w:ℕ) (r:Record n) :=
  (⟨(fromNat w r.weight.num.natAbs,fromNat w r.weight.den),0⟩:WithGates (Word w×Word w))

private theorem true_words (r:Record n) (w:ℕ) (fits:rowBits r≤w) :
    labelValue (originalWords w r).result=r.weight ∧ 0<val (originalWords w r).result.2 ∧ (originalWords w r).gates≤0 := by
  have inc:2^(rowBits r)≤2^w:=Nat.pow_le_pow_right (by decide) fits
  have num:val (fromNat w r.weight.num.natAbs)=r.weight.num.natAbs:=fromNat_val _ _ ((row_fits r).1.trans_le inc)
  have den:val (fromNat w r.weight.den)=r.weight.den:=fromNat_val _ _ ((row_fits r).2.trans_le inc)
  simp only [originalWords,labelValue,num,den]
  exact ⟨nonnegative_ratio r.weight r.positive.le,r.weight.den_pos,le_rfl⟩

private theorem physical_weight_true (G:GraphInput n) (rows:List (Record n)) (sound:∀x∈rows,x∈G.records)
    (e:Edge n) (seen:e∈rowKeys rows) : WeightDecoded.lower rows.toFinset e=G.w e:=by
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp seen)
  have give (y)(hy:y∈rows.toFinset):y.weight=G.w y.edge:=((G.mem_records y).mp (sound y (List.mem_toFinset.mp hy))).2
  apply le_antisymm (WeightDecoded.lower_le _ G.w (fun y h=>(give y h).le) _ (mem_image_of_mem _ (List.mem_toFinset.mpr hx)))
  rw [←give x (List.mem_toFinset.mpr hx)];exact WeightDecoded.le_lower _ _ (List.mem_toFinset.mpr hx)

private theorem project_max {α β:Type} (f:α→β) (p:β→ℚ) (xs:List α) :
    (xs.argmax (p ∘ f)).map f=(xs.map f).argmax p:=by
  induction xs with
  |nil=>rfl
  |cons a xs ih=>
    simp only [List.map_cons,List.argmax_cons,←ih]
    cases h:xs.argmax (p ∘ f) with
    |none=>rfl
    |some y=>by_cases cmp:p (f a)<p (f y) <;> simp [cmp,Function.comp_def]

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

def trueScore (ids:n≤2^v) (rows:List (Record n)) (w:ℕ) (es:List (Edge n)) :=
  scanScore (fun e=>scanPhysicalReports Record.edge ids e (originalWords w) rows) es zeroRatio 0

def trueResult (ids:n≤2^v) (rows:List (Record n)) :=
  let size:=savedPrecision rows
  let score:=trueScore ids rows (val size.result.word)
  let last:=(a.candidateRows ids).reverse.foldl (visitCandidate score) ⟨none,0⟩
  (⟨last.result,size.gates+last.gates⟩:WithGates (Option (List (Edge n))))

theorem true_result (ids:n≤2^v) (G:GraphInput n) (A:Labeled n) (matchAll:AlwaysMatching A)
    (live:u∈(packets G b A).support) (rows:List (Record n)) (B:ℕ)
    (fit:∀x∈rows,recordBound B x) (sound:∀x∈rows,x∈G.records)
    (covers:∀E∈choices u.keys (lookup u),E⊆rowKeys rows) :
    let w:=val (savedPrecision rows).result.word
    let U:=1+n*(w+1)
    let seek:=rows.length*(6*v+1+0+(20*w+6)*(w+w)+1+8*w)
    let scoreWork:=n*(seek+(15*w+5)*U)
    let z:=a.trueResult ids rows
    (z.result.getD []).toFinset=originalWinner G.w u ∧
    z.gates≤rows.length*(10*(B+2))+(b+1)*(2*scoreWork+(20*U+6)*(U+U)) := by
  intro w U seek scoreWork z
  obtain ⟨pos,valid,small,_,widthWork⟩:=saved_precision rows B fit
  change 1≤w at pos
  have pw:1<2^w:=Nat.one_lt_two_pow (by omega : w≠0)
  let qs:=a.candidateRows ids
  let score:=trueScore ids rows w
  let val:=(weight G.w : Finset (Edge n)→ℚ)
  obtain ⟨sets,unique⟩:=a.candidate_rows G A matchAll live ids
  have each (xs:List (Edge n)) (hx:xs∈qs) :
      let q:=score xs
      q.result.value=val xs.toFinset ∧ 0<Resources.Serial.val q.result.den ∧ q.result.width≤U ∧ q.gates≤scoreWork := by
    let cert:EnumRows xs.toFinset:=⟨xs,List.perm_of_nodup_nodup_toFinset_eq (unique xs hx) (nodup_toList _) (by simp)⟩
    have mem:xs.toFinset∈∅::choices u.keys (lookup u):=sets ▸ List.mem_map.mpr ⟨xs,hx,rfl⟩
    have len:=candidate_card u _ mem
    have kept:xs.toFinset⊆rowKeys rows:=by
      rcases List.mem_cons.mp mem with emp|h
      · rw [emp];exact empty_subset _
      · exact covers _ h
    have right:weight (WeightDecoded.lower rows.toFinset) xs.toFinset=val xs.toFinset:=by
      apply sum_congr rfl
      intro e he
      exact physical_weight_true G rows sound e (kept he)
    have one:=score_reports Record.edge id (fun _=>rfl) ids pw (originalWords w) rows 0 (fun r hr=>true_words r w (valid r hr)) xs.toFinset cert
    simp only [List.map_id_fun,id_eq] at one
    have ss:score xs=scoreReports Record.edge ids (originalWords w) rows xs:=physical_candidate_score ..
    have width:1+xs.toFinset.card*(w+1)≤U:=Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _
    rw [ss]
    exact ⟨one.1.trans right,one.2.1,one.2.2.1.le.trans width,one.2.2.2.trans
      (Nat.mul_le_mul len (Nat.add_le_add_left (Nat.mul_le_mul_left _ width) _))⟩
  have win:=select_best score (val ∘ List.toFinset) U scoreWork qs each
  have proj:((selectBest score qs).result.map List.toFinset)=(∅::choices u.keys (lookup u)).argmax val:=
    (congrArg (Option.map List.toFinset) win.1).trans ((project_max List.toFinset val qs).trans (congrArg (List.argmax val) sets))
  have eq:(a.trueResult ids rows).result=(selectBest score qs).result:=by
    change (qs.reverse.foldl (visitCandidate score) ⟨none,0⟩).result=_
    rw [physical_winner]
  refine ⟨?_,?_⟩
  · change ((a.trueResult ids rows).result.getD []).toFinset=_
    rw [eq]
    have last:=congrArg (fun q:Option (Finset (Edge n))=>q.getD ∅) proj
    cases hp:(selectBest score qs).result <;> simpa [originalWinner,WeightDecoded.heaviest,val,hp] using last
  · change (savedPrecision rows).gates+(qs.reverse.foldl (visitCandidate score) ⟨none,0⟩).gates≤_
    rw [physical_winner]
    apply Nat.add_le_add widthWork
    simpa [qs,candidateRows] using win.2

theorem true_registers (ids:n≤2^v) (rows:List (Record n)) (B:ℕ) (fields:∀x∈rows,recordBound B x)
    (seen:List (Edge n)) (more:seen.length<n) (p q:Fraction)
    (left:p.width≤1+n*(val (savedPrecision rows).result.word+1)) (right:q.width≤1+n*(val (savedPrecision rows).result.word+1)) :
    let w:=val (savedPrecision rows).result.word
    let s:=(trueScore ids rows w seen).result
    (10*(s.width+w+1)+4≤10*(1+n*(B+2))+4) ∧
    (measuredCompare p q).peak≤16*(1+n*(B+2))+3 := by
  intro w s
  have small:w≤B+1:=(saved_precision rows B fields).2.2.1
  have limit:1+n*(w+1)≤1+n*(B+2):=Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.succ_le_succ small)) 1
  have reg:=score_run_storage (fun e=>scanPhysicalReports Record.edge ids e (originalWords w) rows) seen n more
  exact ⟨reg.trans (by gcongr), (measured_compare p q).2.trans (by nlinarith only [left,right,limit])⟩

end ReportArrays
end MatchingPTAS.WeightBlocks
