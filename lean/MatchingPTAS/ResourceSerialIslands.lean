import MatchingPTAS.ResourceSerialFilters
import MatchingPTAS.ResourceSerialCard

namespace MatchingPTAS.Resources.Serial

def coloredBall {n a} (ids : n≤2^a) (color : Finset (Fin n)) (es : List (Edge n)) (x : Fin n) (L : ℕ) :=
  let side:=fun v=>readVertex ids (vertexRows color) v
  let test:=fun e : Edge n=>let s:=side e.lo;let t:=side e.hi;let d:=gAnd s.result t.result
                            WithGates.mk d.result (s.gates+t.gates+d.gates)
  let active:=markedRows test es [] 0
  let ball:=grow ids active.result L ⟨[x],by simp⟩ 0
  WithGates.mk ball.result (active.gates+ball.gates)

theorem colored_ball {n a} (ids : n≤2^a) (color : Finset (Fin n)) (es : List (Edge n)) (x : Fin n) (L : ℕ) :
    let out:=coloredBall ids color es x L
    out.result.rows.toFinset=layers (activeEdges es (fun z=>decide (z∈color))) x L ∧
    out.gates≤es.length*(2*(n*(3*a))+1)+L*(es.length*(4*(n*(3*a))+1)) := by
  intro out
  let side:=fun v=>readVertex ids (vertexRows color) v
  let test:=fun e : Edge n=>let s:=side e.lo;let t:=side e.hi;let d:=gAnd s.result t.result
                            WithGates.mk d.result (s.gates+t.gates+d.gates)
  have c (e : Edge n) : (test e).result=(decide (e.lo∈color) && decide (e.hi∈color)) ∧
      (test e).gates≤2*(n*(3*a))+1:=by
    have hit (v : Fin n) : (side v).result=decide (v∈color):=by
      apply Bool.eq_iff_iff.mpr;rw [(read_vertex ids (vertexRows color) v).1];simp [vertexRows]
    exact ⟨by simp [test,side,gAnd,show (readVertex ids (vertexRows color) e.lo).result=_ from hit e.lo,
      show (readVertex ids (vertexRows color) e.hi).result=_ from hit e.hi],
      by have l:=(read_vertex ids (vertexRows color) e.lo).2;have r:=(read_vertex ids (vertexRows color) e.hi).2
         change (readVertex _ _ _).gates+(readVertex _ _ _).gates+1≤_;omega⟩
  let active:=markedRows test es [] 0
  obtain ⟨ra,ca⟩:=marked_rows test es [] 0 _ (fun e _=>(c e).2)
  have eqa:active.result=activeEdges es (fun z=>decide (z∈color)):=by
    change (markedRows ..).result=_;rw [ra];simp [activeEdges,funext (fun z=>(c z).1)]
  obtain ⟨eqb,cb⟩:=grow_spec ids active.result L x
  have len : active.result.length≤es.length:=by rw [eqa];exact List.length_filter_le ..
  exact ⟨eqb.trans (by rw [eqa]),Nat.add_le_add (by simpa only [Nat.zero_add] using ca)
    (cb.trans (by gcongr))⟩

def legalBall {n a} (ids : n≤2^a) (color : Finset (Fin n)) (M : Finset (Edge n)) (above : Vertices n)
    (w L : ℕ) : WithGates Bool :=
  let small:=listAtMost w L above.rows
  let paint:=checkAll (readVertex ids (vertexRows color)) above.rows 0
  let closed:=closure ids M above.rows.toFinset
  let both:=gAnd small.result paint.result
  let all:=gAnd both.result closed.result
  ⟨all.result,small.gates+paint.gates+closed.gates+both.gates+all.gates⟩

theorem legal_ball {n a} (ids : n≤2^a) (color : Finset (Fin n)) (M : Finset (Edge n)) (above : Vertices n)
    (w L : ℕ) (size : n<2^w) (limit : L+1<2^w) :
    let s:=above.rows.toFinset
    let out:=legalBall ids color M above w L
    out.result=decide (s.card≤L ∧ s.filter (fun v=>decide (v∈color)=true)=s ∧ closedArray M s) ∧
    out.gates≤ n*(5*w)+(6*w+1)+n*(n*(3*a))+M.card*(2*(n*(3*a))+2)+2 := by
  intro s out
  obtain ⟨res,gs⟩:=list_at_most w L above.rows (above.length_le.trans_lt size) limit
  obtain ⟨paint,gp⟩:=check_all (readVertex ids (vertexRows color)) above.rows 0 _
    (fun v _=>(read_vertex ids (vertexRows color) v).2)
  obtain ⟨cr,gc⟩:=closure_spec ids M s
  have side (v : Fin n) : (readVertex ids (vertexRows color) v).result=decide (v∈color):=by
    apply Bool.eq_iff_iff.mpr;rw [(read_vertex ids (vertexRows color) v).1];simp [vertexRows]
  have sem : above.rows.all (fun v=>(readVertex ids (vertexRows color) v).result)=true ↔
      s.filter (fun v=>decide (v∈color)=true)=s:=by
    simp [side,List.all_eq_true,Finset.filter_eq_self,s]
  constructor
  · apply Bool.eq_iff_iff.mpr
    change (((listAtMost w L above.rows).result && (checkAll _ _ 0).result)&& (closure ids M s).result)=true ↔ _
    rw [res,paint,cr,show s.card=above.rows.length from List.toFinset_card_of_nodup above.simple]
    simp only [Bool.and_eq_true,decide_eq_true_eq,sem];tauto
  · change (listAtMost w L above.rows).gates+(checkAll _ _ 0).gates+(closure ids M s).gates+1+1≤_
    simp only [Nat.zero_add] at gp
    rw [gs]
    obtain le := above.length_le
    have s0:=Nat.mul_le_mul_right (5*w) le
    have p0:=gp.trans (Nat.mul_le_mul_right (n*(3*a)) le)
    omega

end MatchingPTAS.Resources.Serial
