import MatchingPTAS.CausalInnerTerminal
import MatchingPTAS.CausalOuterChance

/-! The numeric events used throughout an outer round and the uniform
fixed number of growing inner box prefixes. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PriceRound Price Resources UnknownLength OuterCut LocalPatterns
open scoped Classical
variable {n k cap W O I D : ℕ}

structure OuterSamples (n : ℕ) where
  X : Finset (Fin n)
  d : ℕ
  L : ℕ
  zs : List (Fin n →  Bool)
  χ : Fin n →  Bool
  elapsed : ℕ →  Finset (Edge n)
  markers : ℕ →  Finset (Edge n)
  degrees : ℕ →  ℕ

def instantiate (B : Vector (Box (Record n) cap) k) (G : Finset (Edge n)) (w : Edge n →  ℕ)
    (source : retainedGraph (bankOf B)⊆G) (weights : ∀e∈G,1≤w e ∧ w e≤W)
    (I D outer : ℕ) (f : OuterSamples n) : InnerSeries n k cap W :=
  { boxes:=B,G:=G,source:=source,w:=w,weights:=weights,start:=outer*(I+1)*D
    offset:=fun t=>(outer*(I+1)+(t+1))*D
    ordered:=fun _i _j le=>Nat.mul_le_mul_right D (Nat.add_le_add_left (Nat.succ_le_succ le) _)
    nested:=Nat.mul_le_mul_right D (Nat.le_add_right _ _)
    X:=f.X,d:=f.d,L:=f.L,zs:=f.zs,side:=f.χ,early:=f.elapsed,sample:=f.markers,degree:=f.degrees }

def assigned (o : Fin O) (i I : ℕ) (t : Fin D) : Fin (O*(I+1)*D) :=
  slotID o (⟨min (i+1) I,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (I+1)) t

theorem assigned_inside (o : Fin O) (i I : ℕ) (hi : i<I) (t : Fin D) :
    (assigned o i I t).val < (o.val*(I+1)+(i+1+1))*D := by
  change (o.val*(I+1)+min (i+1) I)*D+t.val<_
  rw [min_eq_left hi]
  have eq : o.val*(I+1)+(i+1+1)=o.val*(I+1)+(i+1)+1 := by omega
  rw [eq,Nat.succ_mul]
  omega

structure CoreBounds (s : InnerSeries n k cap W) (N : ℕ) (τ C ξ r : ℝ)
    (P E : Finset (Edge n)) : Prop where
  scale : 0≤r ∧ r≤opt s.G s.w
  chronological : ∀i<N,s.early i⊆E
  prefixLoss : mass s.w (P∩E)≤τ*opt s.G s.w
  ballMoment : ((∑v,((ball (clear s.X s.H) v (s.R+2)).card-1)^2 : ℕ):ℝ) ≤ C*r
  removed : ∀i<N,((s.Z i).card:ℝ)≤ξ*r

def slotRank (s : InnerSeries n k cap W) (hW : 0<W) (τ β r : ℝ) (T : ℕ → ℕ)
    (i : ℕ) (p : Test W τ) (slot : Fin k) : Prop :=
  let a:=s.data hW i
  let m:=4*τ/W
  let kPrice:=1/τ
  let z:=priceIterates a.view a.wr W (1/(m+kPrice*s.degree i)) m kPrice (T (s.degree i))
  let F:=vertexTest a τ p z
  let J:=(s.J i).filter (fun e=>publicTest a τ p e)
  β*(optimumWeight (keepVertices J F) (fun _=>1):ℝ) ≤
    (optimumWeight (keepVertices (edgeSet (s.eligibleSlot hW τ i p slot)) F) (fun _=>1):ℝ)+
      (β*a.mu τ/4)*r

structure ComparisonEvents (s : InnerSeries n k cap W) (hW : 0<W) (N : ℕ)
    (τ β C ξ r : ℝ) (T : ℕ → ℕ) (P E : Finset (Edge n)) (slot : ℕ → Test W τ → Fin k) : Prop
    extends CoreBounds s N τ C ξ r P E where
  slots : ∀i<N,∀p,slotRank s hW τ β r T i p (slot i p)

/-- The returned physical fractional guarantee in each test telescopes all
the way to an actual matching inside the final retained record bank.
No improvement per price round or per outer round is assumed. -/
theorem archive_from_events (ε κ τ β : ℝ) (W : ℕ) (hW : 0<W) (he : 0≤ε) (hk : 0<κ)
    (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) (fit : 256*τ≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃T : ℕ→ ℕ,∀C : ℝ,0≤C→ ∃ξ : ℝ,0<ξ ∧ ∀{n cap D : ℕ}
      (B : Vector (Box (Record n) cap) (O*(I+1)*D)) (G P : Finset (Edge n)) (w : Edge n→ ℕ)
      (source : retainedGraph (bankOf B)⊆G) (weights : ∀e∈G,1≤w e ∧ w e≤W)
      (data : ℕ→ OuterSamples n) (encode : Test W τ→ Fin D) (E : Finset (Edge n)) (r : ℝ),
      let s:=fun i=>instantiate B G w source weights I D i (data i)
      Feasible G P →  mass w P=opt G w →
      (∀o : Fin O,ComparisonEvents (s o.val) hW I τ β C ξ r T P E (fun i p=>assigned o i I (encode p))) →
      (∀o : Fin O,outerReady G (s o.val).H (s o.val).seed P w (data o.val).χ ε κ) →
      ∃M,Feasible (retainedGraph (bankOf B)) M ∧ (1-ε)*opt G w≤mass w M := by
  intro I O
  obtain ⟨T,atC⟩:=inner_terminal W hW τ β ht ht' hb
  refine ⟨T,?_⟩;intro C hC
  obtain ⟨ξ,hξ,hits⟩:=atC C hC
  refine ⟨ξ,hξ,?_⟩
  intro n cap D B G P w source weights data encode E r s hP optP good ready
  let H:=fun i=>(s i).H
  let M:=fun i=>(s i).seed
  let χ:=fun i=>(data i).χ
  have step (i) : (s i).K I=H (i+1) := by
    change prefixGraph B ((i*(I+1)+(I+1))*D)=prefixGraph B ((i+1)*(I+1)*D)
    rw [Nat.succ_mul i (I+1)]
  have grow (i) : H i⊆H (i+1) := step i ▸ (s i).H_sub I
  have Cmp (i) (hi : i<O) : Inner G (H i) (H (i+1)) (M i) P w (χ i) ((κ/8)*mass w P) := by
    let o : Fin O:=⟨i,hi⟩
    let slots:=fun j p=>assigned o j I (encode p)
    have ok:=good o
    have completed:=hits (s i) P E r slots ok.scale.1 ok.scale.2 ok.chronological ok.prefixLoss
      ok.ballMoment ok.removed (fun j hj p=>assigned_inside o j I hj (encode p)) ok.slots
    intro Q hf extP
    obtain ⟨Q',inB,performance⟩:=completed Q hf extP
    refine ⟨Q',step i ▸ inB,?_⟩
    have nn : 0≤mass w P := by unfold mass;positivity
    have budget : 32*τ≤κ/8 := by linarith only [fit]
    exact performance.trans (add_le_add (le_refl _) (optP ▸ mul_le_mul_of_nonneg_right budget nn))
  have terminal:=terminal_sparse G P w ε κ he hk hP optP H M χ (fun i=>(H (i+1)).card)
    (by change prefixGraph B (0*(I+1)*D)=∅;simp [prefix_zero])
    (fun i=>(prefix_kept B _).trans source) (fun i _=>grow i) (fun i _=>Nat.le_add_left _ _)
    (fun i hi=>⟨(ready ⟨i,hi⟩).1,(ready ⟨i,hi⟩).2.1⟩) (fun i hi=>(ready ⟨i,hi⟩).2.2) Cmp
  obtain ⟨matchEdges,hm,_,quality⟩:=terminal.2
  exact ⟨matchEdges,⟨hm.1.trans (prefix_kept _ _),hm.2⟩,quality⟩

end MatchingPTAS.CausalCall
