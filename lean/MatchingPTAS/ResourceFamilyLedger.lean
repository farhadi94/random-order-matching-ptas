import MatchingPTAS.PrefixBank

/-! Run independent children one at a time, retaining the result of each
finished child. The peak includes earlier outputs while the next child
runs. This works for banks whose branches have different state types. -/
noncomputable section
namespace MatchingPTAS.UnknownLength

structure MeteredChild (A : Type) where
  value : A
  stored : ℕ
  work : ℕ
  peak : ℕ

def runChildFamily : {j : ℕ} → (V : Fin j→Type) → (∀i,PMF (MeteredChild (V i))) →
    PMF (MeteredChild (∀i,V i))
  | 0,_,_ => PMF.pure ⟨fun i=>Fin.elim0 i,0,0,0⟩
  | j+1,V,law =>
    (law 0).bind (fun a=>(runChildFamily (fun i : Fin j=>V i.succ) (fun i=>law i.succ)).map
      (fun s=>⟨Fin.cons a.value s.value,a.stored+s.stored,a.work+s.work,
        max a.peak (a.stored+s.peak)⟩))

theorem child_family_law {j : ℕ} (V : Fin j→Type) (law : ∀i,PMF (MeteredChild (V i))) :
    (runChildFamily V law).map MeteredChild.value=drawFamily V (fun i=>(law i).map MeteredChild.value) := by
  induction j with
  | zero=>simp only [runChildFamily,drawFamily,PMF.pure_map]
  | succ j ih=>
    let tail:=fun i : Fin j => V i.succ
    let p:=fun i : Fin j => law i.succ
    simp only [runChildFamily,drawFamily,PMF.map_bind,PMF.bind_map]
    apply congrArg ((law 0).bind)
    funext a
    have eq:=ih tail p
    rw [←eq]
    simp only [PMF.map_comp,Function.comp_apply,Function.comp_def,p,tail]

theorem child_family_resources {j : ℕ} (V : Fin j→Type) (law : ∀i,PMF (MeteredChild (V i)))
    (stored work scratch : ℕ)
    (child : ∀i,∀a∈(law i).support,a.stored≤stored ∧ a.work≤work ∧ a.peak≤scratch) :
    ∀s∈(runChildFamily V law).support,
      s.stored≤j*stored ∧ s.work≤j*work ∧ s.peak≤j*stored+scratch := by
  induction j with
  | zero=>
    intro s got
    simp only [runChildFamily,PMF.support_pure,Set.mem_singleton_iff] at got
    subst s
    simp
  | succ j ih=>
    intro s got
    obtain ⟨a,ha,hs⟩:=(PMF.mem_support_bind_iff _ _ _).mp got
    obtain ⟨t,ht,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hs
    obtain ⟨as,aw,ap⟩:=child 0 a ha
    obtain ⟨ts,tw,tp⟩:=ih (fun i=>V i.succ) (fun i=>law i.succ) (fun i=>child i.succ) t ht
    simp only [Nat.succ_mul]
    exact ⟨by omega,by omega,max_le (by omega) (by omega)⟩

end MatchingPTAS.UnknownLength
