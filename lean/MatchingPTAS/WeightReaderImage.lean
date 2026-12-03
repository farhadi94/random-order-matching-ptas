import MatchingPTAS.WeightHorizonFamily

noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength

/-- Shared read-only tables occupy their image size while a copy is live,
including between two arrivals and while other active copies run. -/
def keepImage {A : Labeled n} (r : ChildReader A) (bits : ℕ) : ChildReader A where
  resident s:=bits+r.resident s
  start:=r.start.map (withHeader bits)
  step s x:=(r.step s x).map (withHeader bits)

theorem keep_image_paid {n b} (A : Labeled n) (r : ChildReader A) (S W P bits : ℕ)
    (old : RoutedChild (b:=b) A r.resident r.start r.step S W P) :
    let q:=keepImage r bits
    RoutedChild (b:=b) A q.resident q.start q.step (bits+S) W (bits+P):=by
  intro q
  have bound (p : PMF (MeteredChild A.core.State)) (h:childLimit p S W P) :
      childLimit (p.map (withHeader bits)) (bits+S) W (bits+P):=by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨s,w,t⟩:=h v hv
    exact ⟨Nat.add_le_add_left s _,w,Nat.add_le_add_left t _⟩
  have values (p : PMF (MeteredChild A.core.State)) :
      (p.map (withHeader bits)).map MeteredChild.value=p.map MeteredChild.value:=by rw [PMF.map_comp];rfl
  refine ⟨(values r.start).trans old.starts,bound _ old.startCost,?_,?_⟩
  · intro g yes xs num src s reached;exact Nat.add_le_add_left (old.stored g yes xs num src s reached) _
  · intro g yes xs num src s reached e valid
    obtain ⟨law,cost⟩:=old.receives g yes xs num src s reached e valid
    exact ⟨(values _).trans law,bound _ cost⟩

def chargeAccess (work temp : ℕ) (z : MeteredChild α) : MeteredChild α:=
  ⟨z.value,z.stored,work+z.work,temp+z.peak⟩

def fundPublic {A : Labeled n} (r : ChildReader A) (image reads : ℕ) : ChildReader A :=
  let base:=paySetup r image image
  keepImage {base with
    start:=base.start.map (chargeAccess reads image)
    step:=fun s x=>(base.step s x).map (chargeAccess reads image)} image

theorem fund_public {n b} (A : Labeled n) (r : ChildReader A) (S W P image reads : ℕ)
    (valid : RoutedChild (b:=b) A r.resident r.start r.step S W P) :
    let q:=fundPublic r image reads
    RoutedChild (b:=b) A q.resident q.start q.step (image+S) (reads+(image+W)) (image+(image+max image P)):=by
  intro q
  let z:=paySetup r image image
  have c:=setup_paid A r S W P image image valid
  let advance (s:A.core.State) (x:Record n):=(z.step s x).map (chargeAccess reads image)
  let base : ChildReader A:=⟨z.resident,z.start.map (chargeAccess reads image),advance⟩
  have rv (p : PMF (MeteredChild A.core.State)) :
      (p.map (chargeAccess reads image)).map MeteredChild.value=p.map MeteredChild.value:=by rw [PMF.map_comp];rfl
  have costs (p : PMF (MeteredChild A.core.State)) (h:childLimit p S (image+W) (max image P)) :
      childLimit (p.map (chargeAccess reads image)) S (reads+(image+W)) (image+max image P):=by
    intro t ht
    obtain ⟨y,hy,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ht
    have a:=h y hy
    exact ⟨a.1,Nat.add_le_add_left a.2.1 _,Nat.add_le_add_left a.2.2 _⟩
  have add : RoutedChild (b:=b) A base.resident base.start base.step S (reads+(image+W)) (image+max image P):=by
    refine ⟨(rv _).trans c.starts,costs _ c.startCost,c.stored,?_⟩
    intro g h xs len src s live x ok
    obtain ⟨law,bill⟩:=c.receives g h xs len src s live x ok
    exact ⟨(rv _).trans law,costs _ bill⟩
  exact keep_image_paid A base _ _ _ image add

end MatchingPTAS.WeightBlocks
