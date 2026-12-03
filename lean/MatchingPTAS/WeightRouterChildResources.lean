import MatchingPTAS.WeightRouterPaidDispatch
import MatchingPTAS.WeightRouterLiveMemory

/-! Space and work of the children on a single routed arrival. An existing
child is looked up by handle. A new child can both initialize and consume
the same input. Peak space includes the initialized state during that step. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources

def childLimit (p : PMF (MeteredChild α)) (S W P : ℕ) :=
  ∀a∈p.support,a.stored≤S ∧ a.work≤W ∧ a.peak≤P

theorem child_then_resources (p : PMF (MeteredChild α)) (f : α → PMF (MeteredChild β))
    (S W P : ℕ) (first : childLimit p S W P)
    (next : ∀a∈p.support,childLimit (f a.value) S W P) :
    childLimit (childThen p f) S (2*W) (S+P) := by
  intro z hz
  obtain ⟨a,ha,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨d,hd,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp rest
  obtain ⟨bs,bw,bp⟩:=first a ha
  obtain ⟨ds,dw,dp⟩:=next a ha d hd
  exact ⟨ds,by change a.work+d.work≤2*W;omega,max_le (by omega) (Nat.add_le_add bs dp)⟩

theorem metered_key_resources {n b : ℕ} (A : Labeled n) (x : Record n)
    (old : List (Key b×A.core.State)) (d : BankUpdate b) (k : Key b)
    (resident : A.core.State → ℕ) (start : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) (init : childLimit start S W P)
    (held : ∀s,(lookupKey k old).result=some s → resident s≤S)
    (born : ∀z,(lookupKey k d.forwarded).result=some z → ∀a∈start.support,
      childLimit (advance a.value (inputWithUnits x z)) S W P)
    (updated : ∀s,(lookupKey k old).result=some s → ∀z,(lookupKey k d.forwarded).result=some z →
      childLimit (advance s (inputWithUnits x z)) S W P) :
    childLimit (meteredKey A x old d k resident start advance) S (2*W) (S+P) := by
  let prev:=match (lookupKey k old).result with
    | none=>start | some s=>PMF.pure (⟨s,resident s,0,0⟩ : MeteredChild _)
  have bounds : childLimit prev S W P := by
    cases hh:(lookupKey k old).result with
    | none=>simpa only [prev,hh] using init
    | some s=>
      intro a ha
      simp only [prev,hh,PMF.support_pure,Set.mem_singleton_iff] at ha
      subst a
      exact ⟨held s hh,Nat.zero_le _,Nat.zero_le _⟩
  cases eq:(lookupKey k d.forwarded).result with
  | none=>
    simp only [meteredKey,eq]
    intro a ha
    obtain ⟨s,w,p⟩:=bounds a ha
    exact ⟨s,by omega,by omega⟩
  | some z=>
    simp only [meteredKey,eq]
    apply child_then_resources prev _ S W P bounds
    intro a ha
    cases hh:(lookupKey k old).result with
    | none=>
      exact born z eq a (by simpa only [prev,hh] using ha)
    | some s=>
      simp only [prev,hh,PMF.support_pure,Set.mem_singleton_iff] at ha
      subst a
      exact updated s hh z eq

theorem directory_resources {n b : ℕ} (A : Labeled n) (x : Record n) (old : List (Key b×A.core.State))
    (d : BankUpdate b) (once : d.keys.Nodup) (resident : A.core.State → ℕ)
    (start : PMF (MeteredChild A.core.State)) (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P T : ℕ) (size : d.keys.length≤T)
    (bounded : ∀k∈d.keys,childLimit (meteredKey A x old d k resident start advance) S W P) :
    childLimit (chargeDirectory A x old d once resident start advance) (T*S) (T*W) (T*S+P) := by
  let law:=fun k : d.keys.toFinset=>meteredKey A x old d k.val resident start advance
  have bound:=metered_on_resources d.keys once law S W P (fun i=>bounded i.val (List.mem_toFinset.mp i.property))
  intro a ha
  obtain ⟨s,hs,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ha
  obtain ⟨b1,b2,b3⟩:=bound s hs
  exact ⟨b1.trans (Nat.mul_le_mul_right _ size),b2.trans (Nat.mul_le_mul_right _ size),
    b3.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _)⟩

end MatchingPTAS.WeightBlocks
