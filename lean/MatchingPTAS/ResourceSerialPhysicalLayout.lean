import MatchingPTAS.ResourceSerialTemplateBudget

noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

theorem tuned_physical_layout {W} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃U cl s M Ch c : ℕ,∃fixed : GeometryData (t.program I 0 scoreDen).spec s M,
    ∃T Q L C R Z Y : ℕ,∃P : Polynomial ℕ,∀n h B guard,0<n→
      let Λ:=logBudget n h
      let a:=t.program I n scoreDen
      let cap:=t.capacity I n
      let out:=Q*Λ^2+2+L*Λ
      let count:=wordBits (a.K*cap+cap+1)
      let clock:=wordBits (T*Λ+3)
      let z:=Z+Λ+1
      let w:=Y*(Λ+1)
      ∃m : RegisterMachine a n cap out Λ,∃A fee,
        (∀G : GraphInput n,WeightBlocks.IntegerInput G W→m.Model (GoodLabel G B) A fee) ∧
        m.B=B ∧ m.C=C ∧ m.S=T*Λ ∧ m.units=inputUnits ∧ m.rateWidth=R*Λ^2 ∧
        m.countWidth=count ∧ m.clockWidth=clock ∧ m.guardWidth=guard ∧
        val m.one=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2) (a.code (n:=n) (cap:=cap) inputUnits).group).prod ∧
        (∀j,(a.spec j).stages≤T*Λ) ∧ val m.one≤A ∧ A<2^(Q*Λ^2) ∧ n^2*A<2^(Q*Λ^2) ∧ m.S<2^(Q*Λ^2) ∧ n^2*A+A<2^out ∧
        (∀s∈a.schedule,Permitted (a.code (n:=n) (cap:=cap) inputUnits) (val m.one) A (T*Λ) s.1) ∧
        fee≤P.eval (n+cap+Λ+B+z+w+out) ∧
        let q:=(2*(s+s*(Ch+1)*M+1)+c+1)*Λ
        let ratio:=configuredScale a (literalGeometry t I n scoreDen fixed) q
        m.score=physicalScore m.ids a B U z w cl m.one ratio ∧
        (∃H,Nonempty (WidthMenu a n cap Λ B U z w cl H)) ∧
        (∀v,(a.spec v).stages≤Ch*Λ) ∧ ∀j i,0<(installedKernel a j i).common ∧ (installedKernel a j i).common≤2^c := by
  obtain ⟨U,cl,s,M,Ch,c,fixed,T,Q,L,C,R,Z,Y,P,install⟩:=tuned_scanned_layout t I
  let q:=2*(s+s*(Ch+1)*M+1)+c+1
  let base:=t.program I 0 scoreDen
  let D:=fun j:Fin base.K=>(installedKernel base j 0).support
  obtain ⟨F,fits⟩:=template_budget D cl
  refine ⟨U,cl,s,M,Ch,c,fixed,T,Q,L,C,R,Z,Y,P+F,?_⟩
  intro n h B guard hn Λ a cap out count clock z w
  obtain ⟨m,A,fee,model,hB,hC,hS,unit,rate,nc,stage,gw,den,ht,ua,ac,nac,sc,room,permitted,speed,sel,menu,height,common⟩:=
    install n h B guard hn
  let data:=literalGeometry t I n scoreDen fixed
  let ratio:=configuredScale a data (q*Λ)
  obtain ⟨hfee,⟨wide⟩⟩:=menu
  let more:=univ.sup (fun j:Fin a.K=>(D j+1)*((cap+1)^D j*templatePositionCost (D j) Λ cl))
  let machine:RegisterMachine a n cap out Λ:={m with score:=physicalScore m.ids a B U z w cl m.one ratio}
  have models (G:GraphInput n) (ints:WeightBlocks.IntegerInput G W) : machine.Model (GoodLabel G B) A (fee+more):=by
    let old:=model G ints
    refine ⟨old.positive,old.unitBound,old.stamp,old.link,old.thresholds,old.rates,old.cuts,?_⟩
    intro s source g i good j group prior xs fit live x
    obtain ⟨value,bill⟩:=old.scores s source g i good j group prior xs fit live x
    rw [sel] at value bill
    obtain ⟨same,cost⟩:=physical_score_words m.ids a B U z w cl hfee wide m.one ratio s j i xs x fit
    exact ⟨(congrArg (loadValue (val m.one)) same).trans value,cost.trans (Nat.add_le_add bill (le_sup (f:=fun j:Fin a.K=>(D j+1)*((cap+1)^D j*templatePositionCost (D j) Λ cl)) (mem_univ j)))⟩
  let x:=n+cap+Λ+B+z+w+out
  have capFit:cap≤x:=by dsimp [x];omega
  have vFit:Λ≤x:=by dsimp [x];omega
  have wFit:w≤x:=by dsimp [x];omega
  have fFit:more≤F.eval x:=fits cap Λ x capFit vFit
  have pay:fee+more≤(P+F).eval x:=by rw [Polynomial.eval_add];exact Nat.add_le_add speed fFit
  exact ⟨machine,A,fee+more,models,hB,hC,hS,unit,rate,nc,stage,gw,den,ht,ua,ac,nac,sc,room,permitted,
    pay,rfl,⟨hfee,⟨wide⟩⟩,height,common⟩

end MatchingPTAS.Resources.Serial
