import MatchingPTAS.ResourceSerialInstalledStartup

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset
variable {O I W : ℕ} {τ : ℚ}

noncomputable def cacheScale {s M} (a:ProgramRecipe O I W τ) (H Λ c:ℕ) (data:GeometryData a.spec s M)
    (j:Fin a.K) (i:ℕ) :=
  let slot:=startSlot (priceSlots W τ) j
  let q:=(2*(s+s*(H+1)*M+1)+c+1)*Λ
  let g:=stageFields a.spec H Λ data slot i
  let job:=packScale q (data.numerator slot) g.result.1.1 g.result.1.2 g.result.2 (installedKernel a j i).common
  WithGates.mk job.result (g.gates+job.gates)

theorem sum_stage_fee {k} (st:Fin k→ℕ) (job:Fin k→ℕ→ℕ) (S U:ℕ)
    (height:∀j,st j≤S) (work:∀j i,job j i≤U) :
    (∑ j : Fin k, ∑ i∈range (st j+1),job j i)≤k*((S+1)*U):=by
  have rows (j:Fin k) : (∑i∈range (st j+1),job j i)≤(S+1)*U:=by
    apply (sum_le_sum (s:=range (st j+1)) (g:=fun _=>U) (fun i _=>work j i)).trans
    simpa using Nat.mul_le_mul_right U (Nat.add_le_add_right (height j) 1)
  simpa using sum_le_sum (s:=univ) (g:=fun _:Fin k=>(S+1)*U) (fun j _=>rows j)

def publicDegreeFee (s M H Λ o:ℕ) :=
  let w:=(s+s*(H+1)*M+2)*Λ
  2*((H*Λ+M)*(w*(10*(w+w))))+(w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2)))+
    (o*(10*(w+o))+(w+2)*(10*(w+(w+2)))+(w+o)*(6*(w+(w+2)+1+1)))

def publicFactorFee (s M H Λ o:ℕ) :=
  let a:=(s+s*(H+1)*M+2)*Λ;let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
  stageMakeCost H M Λ a q+((2*q+1)*(6*q+q*(6*(q+1)))+2*(q*(6*(q+1))))+
    o*(10*(o+o))+o*(10*(o+o))

def publicWork (k s M T H c Q L Λ:ℕ) :=
  let o:=Q*Λ^2+2+L*Λ
  let a:=(s+s*(H+1)*M+2)*Λ;let q:=(2*(s+s*(H+1)*M+1)+c+1)*Λ
  voteInitMajor k s M T Λ+k*(T*Λ)*publicFactorFee s M T Λ o+
    k*((T*Λ+1)*publicDegreeFee s M T Λ o)+k*((H*Λ+1)*stageMakeCost H M Λ a q)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
theorem public_work_poly (k s M T H c Q L : ℕ) : PolyCost (publicWork k s M T H c Q L):=by
  let o:=fun x:ℕ=>Q*x^2+2+L*x
  have oh:PolyCost o:=by change PolyCost (fun x=>Q*x^2+2+L*x);polycost
  have degree:PolyCost (fun x=>publicDegreeFee s M T x (o x)):=by
    simp only [publicDegreeFee];polycost
  have factor:PolyCost (fun x=>publicFactorFee s M T x (o x)):=by
    simp only [publicFactorFee,stageMakeCost];polycost
  have scales:PolyCost (fun x=>stageMakeCost H M x ((s+s*(H+1)*M+2)*x)
      ((2*(s+s*(H+1)*M+1)+c+1)*x)):=by simp only [stageMakeCost];polycost
  have vote:=vote_init_poly k s M T
  change PolyCost (fun x=>publicWork k s M T H c Q L x)
  dsimp only [publicWork];polycost

end MatchingPTAS.Resources.Serial

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset
variable {O I W n cap v out : ℕ} {τ:ℚ} {a:ProgramRecipe O I W τ}

noncomputable def startupWork (m:RegisterMachine a n cap out v) {s M} (T H c:ℕ) (data:GeometryData a.spec s M) :=
  let gs:=a.spec;let group:=(a.code (n:=n) (cap:=cap) m.units).group
  let ker:=fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
  let vote:=∑j:Fin a.K,((∑i∈range ((gs j).stages+1),(computedIncrement gs T v data j i).gates)+
    (buildRateBank gs T v data j (m.rateWidth+1) true).gates+(buildRateBank gs T v data j (m.rateWidth+1) false).gates)
  let unit:=factorFold (storedFactor gs ker group T v data out) (configuredFactors gs group) (fromNat out 1)
  let cuts:=∑j:Fin a.K,∑i∈range ((gs (group j)).stages+1),(compiledCut gs T v data m.one (group j) i).gates
  let scales:=∑j:Fin a.K,∑i∈range ((gs (group j)).stages+1),(cacheScale a H v c data j i).gates
  vote+unit.gates+cuts+scales

/-- Sum the gates of the actual four startup computations. All vote
addresses and all stage cutoffs, denominators, and scale registers
are included, even if the input stops before a given physical window. -/
theorem startup_work (m:RegisterMachine a n cap out v) (P:Record n→Prop) (A fee:ℕ) (model:m.Model P A fee)
    {s M} (T H c Q L:ℕ) (data:GeometryData a.spec s M) (positive:0<v)
    (st:∀j,(a.spec j).stages≤T*v) (sh:∀j,(a.spec j).stages≤H*v)
    (cfit:∀j i,0<(installedKernel a j i).common ∧ (installedKernel a j i).common≤2^c)
    (grid:val m.one=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2)
      (a.code (n:=n) (cap:=cap) m.units).group).prod) (bits:out=Q*v^2+2+L*v) :
    startupWork m T H c data≤publicWork a.K s M T H c Q L v:=by
  let group:=(a.code (n:=n) (cap:=cap) m.units).group;let gs:=a.spec
  let ker:=fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2
  have pos:0<(gridFactors gs ker group).prod:=grid ▸ model.positive
  have room:(gridFactors gs ker group).prod<2^out:=grid ▸ val_lt m.one
  have unit:=(initialized_grid gs ker group T v data out st positive (fun j=>(cfit j 0).1) pos room).2
  have votes:=(initialized_votes gs T v data st positive (m.rateWidth+1)).2
  have cuts:=sum_stage_fee (fun j=>(gs (group j)).stages) (fun j i=>(compiledCut gs T v data m.one (group j) i).gates)
    (T*v) (publicDegreeFee s M T v out) (fun j=>st (group j))
    (fun j i=>(compiled_cut gs T v data st positive m.one (group j) i (m.limit j i) (model.cuts j i)).2)
  let small:=(s+s*(H+1)*M+2)*v;let q:=(2*(s+s*(H+1)*M+1)+c+1)*v
  have scales:=sum_stage_fee (fun j=>(gs (group j)).stages) (fun j i=>(cacheScale a H v c data j i).gates)
    (H*v) (stageMakeCost H M v small q) (fun j=>sh (group j)) (fun j i=>
      (compiled_scale a H v c data sh positive j i (cfit j i).1 (cfit j i).2).2)
  have all:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add votes unit) cuts) scales
  dsimp only [publicWork]
  rw [←bits]
  convert all using 1 <;> first | rfl | (dsimp only [startupWork,publicFactorFee,ker,group,gs,small,q];ring)

end MatchingPTAS.Resources.Serial
