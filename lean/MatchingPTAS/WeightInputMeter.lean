import MatchingPTAS.WeightMeteredStream
import MatchingPTAS.ResourceInputFractions

/-! Charge the original numerator and denominator on the transition that
consumes them. Only the current record's encoding precision is needed. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength

def inputWork (B v : ℕ) :=
  (2*B+1)*(6*B+B*(6*(B+1)))+2*(B*(6*(B+1)))+4*B+2*v

def inputRead {n : ℕ} (A : OnePass n) (v : ℕ) (init : PMF (MeteredChild A.State))
    (advance : A.State → Record n → PMF (MeteredChild A.State)) (xs : List (InputFraction n)) :=
  xs.foldl (fun p a=>childThen p (fun s=>(advance s a.decoded).map (fun z=>
    (⟨z.value,z.stored,a.convert.gates+4*a.width+2*v+z.work,
       max (13*a.width+5+2*v) (2*a.width+2*v+z.peak)⟩ : MeteredChild _)))) init

theorem input_read_cost {n : ℕ} (A : OnePass n) (v : ℕ) (init : PMF (MeteredChild A.State))
    (advance : A.State → Record n → PMF (MeteredChild A.State))
    (ok : List (Record n) → Prop) (closed : ∀xs x,ok (xs++[x]) → ok xs)
    (S W P initialWork initialPeak B : ℕ) (law : init.map MeteredChild.value=A.start)
    (initial : childLimit init S initialWork initialPeak)
    (step : ∀ys e,ok (ys++[e]) → ∀s∈(A.read A.start ys).support,
      (advance s e).map MeteredChild.value=A.step s e ∧ childLimit (advance s e) S W P)
    (xs : List (InputFraction n)) (valid : ok (xs.map InputFraction.record)) (width : ∀a∈xs,a.width≤B) :
    let p:=inputRead A v init advance xs
    p.map MeteredChild.value=A.read A.start (xs.map InputFraction.record) ∧
      childLimit p S (initialWork+xs.length*(inputWork B v+W)) (max initialPeak (S+(13*B+5+2*v)+P)) := by
  induction xs using List.reverseRecOn with
  | nil=>
    refine ⟨law,?_⟩
    intro z hz
    obtain ⟨st,w,p⟩:=initial z hz
    exact ⟨st,by simpa using w,p.trans (le_max_left ..)⟩
  | append_singleton ys a ih=>
    have okNow : ok (ys.map InputFraction.record++[a.record]):=by simpa using valid
    obtain ⟨prior,bill⟩:=ih (closed _ _ okNow) (fun y hy=>width y (List.mem_append_left _ hy))
    let q:=inputRead A v init advance ys
    let fee:=a.convert.gates+4*a.width+2*v
    let add:=fun z : MeteredChild A.State=>
      (⟨z.value,z.stored,fee+z.work,max (13*a.width+5+2*v) (2*a.width+2*v+z.peak)⟩ : MeteredChild A.State)
    let after:=fun s=>(advance s a.decoded).map add
    have extend : inputRead A v init advance (ys++[a])=childThen q after:=by
      simp [q,inputRead,List.foldl_append,after,add,fee]
    rw [extend]
    have same : q.map MeteredChild.value=A.read A.start (ys.map InputFraction.record):=prior
    have current (z) (hz:z∈q.support) : z.value∈(A.read A.start (ys.map InputFraction.record)).support:=by
      rw [←same];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    constructor
    · rw [child_then_law,same,List.map_append,A.read_append]
      change (A.read A.start _).bind _=(A.read A.start _).bind _
      rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind (A.read A.start _) (fun s=>A.step s a.record)]
      apply congrArg (PMF.bindOnSupport _)
      funext s hs
      change ((advance s a.decoded).map add).map MeteredChild.value=_
      rw [PMF.map_comp,a.decoded_record]
      exact (step _ _ okNow s hs).1
    · have small:=width a (by simp)
      have arithmetic:=a.canonical.2.2
      have feeBound : fee ≤ inputWork B v:=by
        apply (Nat.add_le_add_right (Nat.add_le_add arithmetic le_rfl) _).trans
        unfold inputWork;gcongr
      intro z hz
      obtain ⟨o,ho,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨a',ha',rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp rest
      obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ha'
      rw [a.decoded_record] at hu
      obtain ⟨stored,cost,peak⟩:=(step _ _ okNow o.value (current o ho)).2 u hu
      obtain ⟨previous,w,p⟩:=bill o ho
      refine ⟨stored,?_,max_le p (le_trans ?_ (le_max_right ..))⟩
      · change o.work+(fee+u.work)≤_
        simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
          Nat.add_le_add w (Nat.add_le_add feeBound cost)
      · change o.stored+max (13*a.width+5+2*v) (2*a.width+2*v+u.peak)≤_
        omega

end MatchingPTAS.WeightBlocks
