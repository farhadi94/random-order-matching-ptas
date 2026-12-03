import MatchingPTAS.ResourceSerialOriginalCallback

namespace MatchingPTAS.Resources.Serial

/-- n,cap,vertex and counter precision are variable. The single work unit
counts a scan against every saved vertex or every saved original label. -/
def LabelScan (f : ℕ→ℕ→ℕ→ℕ→ℕ) : Prop :=
  ∃c : ℕ,∀n m v z x,0<x→v≤x→z≤x→n*v≤x→m*v≤x→m≤x→f n m v z≤c*x

theorem LabelScan.literal (k : ℕ) : LabelScan (fun _ _ _ _=>k):=
  ⟨k,fun _ _ _ _ _ hx _ _ _ _ _=>Nat.le_mul_of_pos_right _ hx⟩
theorem LabelScan.bits : LabelScan (fun _ _ v _=>v):=⟨1,by intros;simp;assumption⟩
theorem LabelScan.prec : LabelScan (fun _ _ _ z=>z):=⟨1,by intros;simp;assumption⟩
theorem LabelScan.vertices : LabelScan (fun n _ v _=>n*v):=⟨1,by intros;simp;assumption⟩
theorem LabelScan.labels : LabelScan (fun _ m v _=>m*v):=⟨1,by intros;simp;assumption⟩

theorem LabelScan.rows : LabelScan (fun _ m _ _=>m):=⟨1,by intros;simp;assumption⟩

theorem LabelScan.sum {f g} (l:LabelScan f) (r:LabelScan g) : LabelScan (fun n m v z=>f n m v z+g n m v z):=by
  obtain ⟨a,ha⟩:=l;obtain ⟨b,hb⟩:=r;refine ⟨a+b,?_⟩;intro n m v z x p s u e h mc
  rw [Nat.add_mul];exact Nat.add_le_add (ha _ _ _ _ _ p s u e h mc) (hb _ _ _ _ _ p s u e h mc)
theorem LabelScan.left {f} (k : ℕ) (l:LabelScan f) : LabelScan (fun n m v z=>k*f n m v z):=by
  obtain ⟨a,ha⟩:=l;refine ⟨k*a,?_⟩;intro n m v z x p s u e h mc
  rw [Nat.mul_assoc];exact Nat.mul_le_mul_left k (ha _ _ _ _ _ p s u e h mc)
theorem LabelScan.right {f} (k : ℕ) (l:LabelScan f) : LabelScan (fun n m v z=>f n m v z*k):=by
  simpa only [Nat.mul_comm _ k] using l.left k

syntax "labelscan" : tactic
macro_rules | `(tactic| labelscan) => `(tactic|
  first | assumption | exact LabelScan.bits | exact LabelScan.prec
        | exact LabelScan.rows | exact LabelScan.vertices | exact LabelScan.labels
        | apply LabelScan.literal
        | apply LabelScan.sum <;> labelscan
        | apply LabelScan.left <;> labelscan
        | apply LabelScan.right <;> labelscan)

theorem original_grid_linear (k u D t : ℕ) : LabelScan (fun _ m v _=>gridBudget k m v u D t):=by
  induction t with
  | zero=>exact LabelScan.literal _
  | succ t ih=>
    simp only [gridBudget,termCost,show ∀m v,k*m*(6*v)=k*(6*(m*v)) by intros;ring]
    labelscan

theorem original_linear {k b} (r : TestRecipe k b) (D u B : ℕ) :
    LabelScan (fun n m v z=>originalCallbackSpace r n m v B D u z):=by
  have grid:=original_grid_linear k u D r.iterations
  simp only [originalCallbackSpace,oldCost,show ∀m v,m*(6*v+6*B+4)=6*(m*v)+(6*B+4)*m by intros;ring,islandCost,degreeGates,maskGates,freeGates,
    show ∀m v,k*m*(6*v)=k*(6*(m*v)) by intros;ring,
    show ∀m v,m*(6*v)=6*(m*v) by intros;ring,
    show ∀n v,n*(3*v)=3*(n*v) by intros;ring]
  labelscan

end MatchingPTAS.Resources.Serial
