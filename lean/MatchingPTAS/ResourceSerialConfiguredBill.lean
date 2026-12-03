import MatchingPTAS.ResourceSerialPaidSource
import MatchingPTAS.ResourceSerialInstalledGrid
import MatchingPTAS.ResourceSerialRun

/-! # One-pass bill for the installed numerical kernel and the large-instance decoder
The width premises are public. Row provenance and scratch capacity are derived
at the frame and candidate boundary that actually generated the charge. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall LocalPatterns QFormula

variable {O I W n cap a : ℕ} {τ : ℚ}

structure WidthMenu (p : ProgramRecipe O I W τ) (n cap a B u z w l H : ℕ) where
  poly : Fin p.K → ℕ → Polynomial ℚ
  ok : ∀j i,let g:=installedKernel p j i;let r:=p.recipes j;let D:=g.support
    (∀q≤D,rootPolynomial g q=(poly j i).eval (q:ℚ)) ∧
    (∀q∈tableLeaves (rootPolynomial g) D,bounded l (wire (.lit q))) ∧
    D<2^z ∧ n<2^z ∧ r.newCutoff+1<2^z ∧ r.oldCutoff+1<2^z ∧ r.seedLimit+1<2^z ∧
    D*W<2^u ∧ (∀q≤r.iterations,max r.priceLimit ((D+1)*(r.priceLimit+1)*(r.common^2)^q)<2^u) ∧
    cap<2^w ∧ 1≤g.d ∧ g.d<2^w ∧ (cap+1)^D*(rootAllowance (poly j i) g*g.d^D)<2^w ∧
    rootGates n cap a g.radius D l (callbackGates r n cap a B D u z) w+
       (D+1)*(10*(w+D+2))+(16*(w+D+2)+1)≤H

def GoodLabel (G : GraphInput n) (B : ℕ) (x : Record n) := x∈G.records ∧ recordBound B x

theorem actual_retained {k b} (G : GraphInput n) (B : ℕ) (s : Frame n k cap b)
    (valid : AllRows (GoodLabel G B) s) :
    ∀q∈retained (fun j : Fin k=>s.boxes[j.val]),q∈G.records:=by
  intro q h
  obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp h
  exact ((valid j).1 _ hj).1

theorem source_boundary {k b} (code : CopyCode n k cap b) (s : Frame n k cap b)
    (P : Record n→Prop) (valid : AllRows P s)
    (amount : Fin k→ℕ→List (Record n)→Fin n→ℕ) (H : ℕ)
    (bound : ∀j i xs u,xs.length≤cap → (∀r∈xs,P r)→amount j i xs u≤H) (op : Window k) :
    boundaryBill code s amount op≤k*(n*H) := by
  cases op with
  | candidates g i=>
    unfold boundaryBill
    calc
      _≤∑ _j : Fin k,n*H:=by
        apply Finset.sum_le_sum;intro j _;split
        · cases state:s.scratch[j.val] with
          | reference st marks=>cases marks with
            | stopped=>simp
            | live rows fit=>
              have ok:= (valid j).2
              rw [state] at ok
              exact (Finset.sum_le_sum (s:=Finset.univ) (fun u _=>bound j i rows u fit ok)).trans_eq (by simp)
          | _=>simp
        · simp
      _=_:=by simp
  | _=>simp [boundaryBill]

noncomputable def signedBill (ids : n≤2^a) (p : ProgramRecipe O I W τ) (B u z w l : ℕ)
    (s : Option (Frame n p.K cap p.B)) (o : Operation n p.K) :=
  match s,o with
  | some f,.boundary b=>boundaryBill (p.code inputUnits) f (fun j i rows x=>(installedSign ids p j i f rows x B u z w l).gates) b
  | _,_=>0

theorem signed_bill (ids : n≤2^a) (p : ProgramRecipe O I W τ) (B u z w l H : ℕ)
    (menu : WidthMenu p n cap a B u z w l H) (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W)
    (s : Option (Frame n p.K cap p.B)) (guard : Frame n p.K cap p.B→Bool)
    (valid : FrameInvariant (GoodLabel G B) guard s) (o : Operation n p.K) :
    signedBill ids p B u z w l s o≤o.cost 0 (p.K*(n*H)) := by
  cases s with
  | none=>cases o <;> simp [signedBill,Op.cost]
  | some s=>
    cases o with
    | arrival _ _=>rfl
    | boundary op=>
      apply source_boundary _ _ (GoodLabel G B) valid.2
      intro j i rows x fit ok
      obtain ⟨poly,con,sf,nf,nc,oc,sc,wb,gb,capFit,lo,hi,prec,bill⟩:=menu.ok j i
      have core:=installed_bits ids p j i s rows x B u z w l (menu.poly j i) G ints
        (actual_retained G B s valid.2) fit (fun e he=>(ok e he).2) (fun j e he=>((valid.2 j).1 e he).2)
        poly con sf nf nc oc sc wb gb capFit lo hi prec
      obtain ⟨_,eq⟩:=installed_sign ids p j i s rows x B u z w l
      rw [eq]
      exact (Nat.add_le_add_right (Nat.add_le_add_right core.2 _) _).trans bill

theorem known_large_data {c retry} (ids : n≤2^a) (p : ProgramRecipe O I W τ) (B u z w l H out : ℕ)
    (menu : WidthMenu p n cap a B u z w l H) (G : GraphInput n) (ints : WeightBlocks.IntegerInput G W)
    (guard : Frame n p.K cap p.B→Bool) (colors : CoinPlan (Vector (Finset (Fin n)) p.B) c)
    (ss : List (Window p.K×Request)) (xs : List (Record n)) (input : ∀x∈xs,GoodLabel G B x)
    (tape : WordTape retry) (range : p.decoderRadius^2*W<2^out)
    (admin : Option (Frame n p.K cap p.B)→Operation n p.K→ℕ) (A Bnd coinBits : ℕ)
    (op : ∀s,FrameInvariant (GoodLabel G B) guard s→∀o,validOp (GoodLabel G B) o→admin s o≤o.cost A Bnd)
    (width : (physicalTree (p.code inputUnits) guard colors ss xs).widthBound coinBits) :
    let code:=p.code (cap:=cap) inputUnits
    let charge:=fun s o=>admin s o+signedBill ids p B u z w l s o
    let meter:=paidPhysical code guard colors ss xs tape charge (fun s=>(eofWork ids code s out).gates)
    let rnd:=serialTree (physicalTree code guard colors ss xs) tape 0 0
    rnd.2+meter.2≤ treeBudget xs.length ss.length p.K cap c*(retry*(2*(6*(coinBits+1)+1)))+
      (xs.length*A+ss.length*(Bnd+p.K*(n*H))+W*n*(((n+1)^p.decoderRadius+1)*probeGates n p.K cap a out p.decoderRadius (2*p.K*cap))) := by
  intro code charge meter rnd
  have size:=paid_pass_source code guard colors ss xs tape (GoodLabel G B) input charge (fun s=>(eofWork ids code s out).gates)
    A (Bnd+p.K*(n*H)) (W*n*(((n+1)^p.decoderRadius+1)*probeGates n p.K cap a out p.decoderRadius (2*p.K*cap)))
  have cp:=serial_tree_cost (physicalTree code guard colors ss xs) tape 0 0 coinBits width
  apply Nat.add_le_add (by simpa only [Nat.zero_add] using cp.2)
  apply size
  · intro s vs o vo
    have q:=op s vs o vo
    have v:=signed_bill ids p B u z w l H menu G ints s guard vs o
    cases o with
    | arrival _ _=>simpa only [charge,signedBill,Op.cost,Nat.add_zero] using Nat.add_le_add q v
    | boundary op=>exact Nat.add_le_add q v
  · intro s _ valid
    exact (physical_eof ids code s G ints rfl (actual_retained G B s valid) out range).2

end MatchingPTAS.Resources.Serial
