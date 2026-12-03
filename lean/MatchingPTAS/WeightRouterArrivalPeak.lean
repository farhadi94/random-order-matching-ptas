import MatchingPTAS.WeightRouterChildResources
import MatchingPTAS.WeightRouterTraffic

/-! A routed update can retain the old dense array until the replacement
directory is complete. Each earlier completed child occupies only a
state slot during later dispatches. Both arrays and all router work
lists are included in the peak. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank UnknownLength Finset
variable {n b:ℕ}

def childArrayCodec {σ:Type} {S:ℕ} (c:Codec σ S) (T:ℕ) :=
  listRegisters c T

theorem pair_child_arrays {σ:Type} {S:ℕ} (c:Codec σ S) (T:ℕ) :
    Nonempty (({xs:List σ // xs.length≤T} × {xs:List σ // xs.length≤T}) ↪ Fin (2^(((S+1)*T)+((S+1)*T)))) :=
  ⟨⟨((childArrayCodec c T).pair (childArrayCodec c T)).put,((childArrayCodec c T).pair (childArrayCodec c T)).inj⟩⟩

def routeStorage (b B n:ℕ) := routingTableBits b B n+16*arithmeticWidth b B (indexBits n)+16
def routeStorageLimit (b B n:ℕ) := (512*(b+1)^3+4*(b+1)*(b^b+1))*(B+1)*(indexBits n+Nat.log b n+1)

theorem arrival_directory_resources (hb:1<b) (hn:0<n) (B:ℕ) (q:List (Record n))
    (fit:∀r∈q,recordBound B r) (x:Record n) (fitX:recordBound B x)
    (A:Labeled n) (s:State (Key b) A.core.State) (sh:s.layout=shape (rules n b) q)
    (ks:List (Key b)) (keys:ks.toFinset=s.layout.keys) (once:ks.Nodup)
    (resident:A.core.State→ℕ) (start:PMF (MeteredChild A.core.State))
    (advance:A.core.State→Record n→PMF (MeteredChild A.core.State)) (S W P:ℕ)
    :
    let prev:=materialize s ks (fun j h=>keys ▸ List.mem_toFinset.mpr h)
    let d:=(serialUpdate b ks s.layout.maximum x).result
    let pos:0≤s.layout.maximum:=by rw [sh]; exact max_nonneg q
    let one:=(update_spec hb ks once _ pos x).2.2.1
    let μ:=chargeDirectory A x prev d one resident start advance
    let T:=b*(b+Nat.log b n+1)
    (∀j∈d.keys,childLimit (meteredKey A x prev d j resident start advance) S (2*W) (S+P)) →
    ∀z∈μ.support,
      z.stored≤T*S ∧
      ks.length*S+z.peak+ks.length+d.keys.length+routeStorage b B n≤
        2*T*(S+1)+S+P+routeStorageLimit b B n ∧
      arrivalWork prev s.layout.maximum x+tableAccesses ks s.layout.maximum x*rowTransferBits B b n+z.work ≤
        42000*(routerScale b B n+1)^6+32*(T+b+1)^2*rowTransferBits B b n+T*(2*W) := by
  intro prev d pos one μ T per
  have same:ks.toFinset=(shape (rules n b) q).keys:=keys.trans (congrArg Layout.keys sh)
  have maxeq:=congrArg Layout.maximum sh
  have lists:=complete_work_lists hb hn B q fit x fitX ks once same
  have measure {j:ℕ} {xs:List (Key b)} (h:∃r:keyRows b B j,r.val.map Subtype.val=xs) : xs.length≤j:=by
    obtain ⟨r,e⟩:=h
    exact ((congrArg List.length e).symm.trans (List.length_map (as:=r.val) (fun k : BoundedKey b B=>k.val))).le.trans r.property
  have old:ks.length≤T:=measure lists.1
  have new:d.keys.length≤T:=by
    dsimp only [d]
    rw [maxeq]
    exact measure lists.2.2.2.2.2.1
  have bound:=directory_resources A x prev d one resident start advance S (2*W) (S+P) T new per
  have e:prev.map Prod.fst=ks:=materialize_keys ..
  have work:=arrival_work hb hn B q fit x fitX prev (e ▸ same) (e ▸ once)
  have traffic:=traffic_at_arrival hb hn B q fit x fitX ks once same
  intro z hz
  obtain ⟨storage,work',peak⟩:=bound z hz
  refine ⟨storage,?_,?_⟩
  · have tmp:routeStorage b B n≤routeStorageLimit b B n:=tables_and_registers ..
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ old) peak) old) new) tmp).trans
    ring_nf;omega
  · rw [maxeq]
    exact Nat.add_le_add (Nat.add_le_add work traffic) work'

theorem arrival_directory_peak (hb:1<b) (hn:0<n) (B:ℕ) (q:List (Record n))
    (fit:∀r∈q,recordBound B r) (x:Record n) (fitX:recordBound B x)
    (A:Labeled n) (s:State (Key b) A.core.State) (sh:s.layout=shape (rules n b) q)
    (ks:List (Key b)) (keys:ks.toFinset=s.layout.keys) (once:ks.Nodup)
    (resident:A.core.State→ℕ) (start:PMF (MeteredChild A.core.State))
    (advance:A.core.State→Record n→PMF (MeteredChild A.core.State)) (S W P:ℕ)
    (startLaw:start.map MeteredChild.value=A.core.start)
    (advanceLaw:∀s x,(advance s x).map MeteredChild.value=A.core.step s x) :
    let prev:=materialize s ks (fun j h=>keys ▸ List.mem_toFinset.mpr h)
    let d:=(serialUpdate b ks s.layout.maximum x).result
    let pos:0≤s.layout.maximum:=by rw [sh]; exact max_nonneg q
    let one:=(update_spec hb ks once _ pos x).2.2.1
    let μ:=chargeDirectory A x prev d one resident start advance
    let T:=b*(b+Nat.log b n+1)
    (∀j∈d.keys,childLimit (meteredKey A x prev d j resident start advance) S (2*W) (S+P)) →
    μ.map MeteredChild.value=(machine b hb A).step s x ∧
    ∀z∈μ.support,
      z.stored≤T*S ∧
      ks.length*S+z.peak+ks.length+d.keys.length+routeStorage b B n≤
        2*T*(S+1)+S+P+routeStorageLimit b B n ∧
      arrivalWork prev s.layout.maximum x+tableAccesses ks s.layout.maximum x*rowTransferBits B b n+z.work ≤
        42000*(routerScale b B n+1)^6+32*(T+b+1)^2*rowTransferBits B b n+T*(2*W) := by
  intro prev d pos one μ T per
  exact ⟨charged_directory hb A x s ks once keys pos resident start advance startLaw advanceLaw,
    arrival_directory_resources hb hn B q fit x fitX A s sh ks keys once resident start advance S W P per⟩

end MatchingPTAS.WeightBlocks
