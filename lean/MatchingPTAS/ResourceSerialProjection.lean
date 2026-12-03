import MatchingPTAS.ResourceSerialTrim

namespace MatchingPTAS.Resources.Serial

def readColor {n a} (ids : n≤2^a) (color : Finset (Fin n)) (x : Fin n) :=
  readVertex ids (vertexRows color) x

theorem read_color {n a} (ids : n≤2^a) (color : Finset (Fin n)) (x : Fin n) :
    (readColor ids color x).result=decide (x∈color) ∧ (readColor ids color x).gates≤n*(3*a) := by
  obtain ⟨e,c⟩:=read_vertex ids (vertexRows color) x
  exact ⟨Bool.eq_iff_iff.mpr (e.trans (by simp [vertexRows])),c⟩

def crosses {n a} (ids : n≤2^a) (color : Finset (Fin n)) (e : Edge n) : WithGates Bool :=
  let a:=readColor ids color e.lo;let b:=readColor ids color e.hi;let diff:=gXor a.result b.result
  ⟨diff.result,a.gates+b.gates+diff.gates⟩

theorem crosses_spec {n a} (ids : n≤2^a) (color : Finset (Fin n)) (e : Edge n) :
    (crosses ids color e).result=decide (decide (e.lo∈color) ≠ decide (e.hi∈color)) ∧
    (crosses ids color e).gates≤2*(n*(3*a))+1 := by
  obtain ⟨l,lc⟩:=read_color ids color e.lo;obtain ⟨h,hc⟩:=read_color ids color e.hi
  constructor
  · simp only [crosses,gXor,l,h];cases decide (e.lo∈color) <;> cases decide (e.hi∈color) <;> decide
  · change (readColor ids color e.lo).gates+(readColor ids color e.hi).gates+1≤_;omega

def freeCode {n a} (ids : n≤2^a) (color : Finset (Fin n)) (M : Finset (Edge n)) (x : Fin n) :=
  checkAll (fun e=>let hit:=incidence ids x e;let c:=crosses ids color e
                   let no:=gNot hit.result;let ok:=gOr no.result c.result
                   WithGates.mk ok.result (hit.gates+c.gates+no.gates+ok.gates)) (edgeArray M) 0

def freeGates (n a D : ℕ) := D*((6*a+1)+(2*(n*(3*a))+1)+2)

theorem free_code {n a} (ids : n≤2^a) (color : Finset (Fin n)) (M : Finset (Edge n)) (x : Fin n) :
    (freeCode ids color M x).result=allowedEndpoint M (fun v=>decide (v∈color)) x ∧
    (freeCode ids color M x).gates≤freeGates n a M.card := by
  let f:=fun e=>let hit:=incidence ids x e;let c:=crosses ids color e
                let no:=gNot hit.result;let ok:=gOr no.result c.result
                WithGates.mk ok.result (hit.gates+c.gates+no.gates+ok.gates)
  have per (e : Edge n) : (f e).result=decide ((x=e.lo ∨ x=e.hi) → (decide (e.lo∈color) ≠ decide (e.hi∈color))) ∧
      (f e).gates≤(6*a+1)+(2*(n*(3*a))+1)+2:=by
    obtain ⟨g,gc⟩:=incidence_spec ids x e
    obtain ⟨h,hc⟩:=crosses_spec ids color e
    constructor
    · apply Bool.eq_iff_iff.mpr;simp only [f,gNot,gOr,g,h,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      tauto
    · change (incidence ids x e).gates+(crosses ids color e).gates+1+1≤_;omega
  obtain ⟨out,work⟩:=check_all f (edgeArray M) 0 _ (fun e _=>(per e).2)
  exact ⟨by simpa only [f,freeCode,allowedEndpoint,funext (fun e=>(per e).1)] using out,
    by simpa only [freeCode,freeGates,f,Nat.zero_add,length_edgeArray] using work⟩

def projectionBits {n a} (ids : n≤2^a) (color : Finset (Fin n)) (fresh seed : Finset (Edge n)) :=
  let f:=fun e : Edge n=>let c:=crosses ids color e;let l:=freeCode ids color seed e.lo
                         let h:=freeCode ids color seed e.hi;let a:=gAnd c.result l.result;let b:=gAnd a.result h.result
                         WithGates.mk b.result (c.gates+l.gates+h.gates+a.gates+b.gates)
  let z:=markedRows f (edgeArray fresh) [] 0
  (z.result.toFinset,z.gates)

theorem projection_bits {n a} (ids : n≤2^a) (color : Finset (Fin n)) (fresh seed : Finset (Edge n)) :
    (projectionBits ids color fresh seed).1=sampleView fresh seed (fun x=>decide (x∈color)) ∧
    (projectionBits ids color fresh seed).2≤fresh.card*(2*(n*(3*a))+1+2*freeGates n a seed.card+2) := by
  let f:=fun e : Edge n=>let c:=crosses ids color e;let l:=freeCode ids color seed e.lo
                         let h:=freeCode ids color seed e.hi;let a:=gAnd c.result l.result;let b:=gAnd a.result h.result
                         WithGates.mk b.result (c.gates+l.gates+h.gates+a.gates+b.gates)
  let side:=fun x=>decide (x∈color)
  have val (e : Edge n) : (f e).result=(decide (side e.lo≠side e.hi) && allowedEndpoint seed side e.lo && allowedEndpoint seed side e.hi) ∧
      (f e).gates≤2*(n*(3*a))+1+2*freeGates n a seed.card+2:=by
    obtain ⟨t,tc⟩:=crosses_spec ids color e;obtain ⟨l,lc⟩:=free_code ids color seed e.lo;obtain ⟨h,hc⟩:=free_code ids color seed e.hi
    exact ⟨by simp [f,gAnd,t,l,h,side], by change (crosses _ _ _).gates+(freeCode _ _ _ _).gates+(freeCode _ _ _ _).gates+1+1≤_;omega⟩
  obtain ⟨e,c⟩:=marked_rows f (edgeArray fresh) [] 0 _ (fun x _=>(val x).2)
  constructor
  · ext x;change x∈(markedRows f _ _ _).result.toFinset↔_
    rw [e];simp [sampleView,funext (fun x=>(val x).1),side]
  · simpa only [projectionBits,f,Nat.zero_add,length_edgeArray] using c

end MatchingPTAS.Resources.Serial
