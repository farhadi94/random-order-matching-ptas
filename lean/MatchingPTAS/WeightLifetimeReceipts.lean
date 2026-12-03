import MatchingPTAS.WeightCopyBitBudget
import MatchingPTAS.WeightRouterTables
import MatchingPTAS.WeightCopyLifetime

/-! Read the receipts emitted by the physical directory in chronological
order. Their prefixes are exactly the records used to charge a child,
including its last receipt before retirement. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources WeightBlocks WeightSparseBank UnknownLength

def receiptAt {n b : ℕ} (xs : List (Record n)) (i : Fin xs.length) (k : Key b) : Option (Record n) :=
  let p:=routeInput b (xs.take i.val)
  let d:=(serialUpdate b p.keys p.high xs[i.val]).result
  ((lookupKey k d.forwarded).result).map (inputWithUnits xs[i.val])

theorem receipt_at {n b : ℕ} (hn : 0<n) (hb : 1<b) (B : ℕ) (xs : List (Record n))
    (fit : ∀x∈xs,recordBound B x) (i : Fin xs.length) (k : Key b) :
    receiptAt xs i k = if k∈WeightBlocks.hits b xs[i.val] ∧ k∈(shape (rules n b) (xs.take (i.val+1))).keys
      then some (reweight b k.1 k.2 xs[i.val]) else none := by
  let q:=xs.take i.val
  let l:=shape (rules n b) q
  let p:=routeInput b q
  let x:=xs[i.val]
  let d:=(serialUpdate b p.keys p.high x).result
  obtain ⟨high,keys,un,_⟩:=unknown_range_trace hb hn B q (fun y hy=>fit y ((List.take_sublist _ _).subset hy))
  have layout : (⟨p.high,p.keys.toFinset⟩ : Layout (Key b))=l := by
    rw [show p.high=l.maximum from high,show p.keys.toFinset=l.keys from keys]
  have valid : 0≤p.high:=high ▸ max_nonneg q
  have facts:=update_spec hb p.keys un p.high valid x
  rw [layout] at facts
  have nxt : shape (rules n b) (xs.take (i.val+1))=update (rules n b) l x:=by
    rw [List.take_succ_eq_append_getElem i.isLt,shape_append]
  let yes:=k∈WeightBlocks.hits b x ∧ k∈(update (rules n b) l x).keys
  have mem (z : ℕ) : (k,z)∈d.forwarded ↔ yes ∧ z=units b k.1 k.2 x.weight := by
    have h:=facts.2.2.2.1 k z
    change (k,z)∈d.forwarded ↔ _ at h
    dsimp only [yes]
    tauto
  have table:=forwarded_lookup d.forwarded k _ _ mem
  have equal : inputWithUnits x (units b k.1 k.2 x.weight)=reweight b k.1 k.2 x:=by
    unfold inputWithUnits reweight;congr 2
    exact_mod_cast max_eq_right (show 1≤units b k.1 k.2 x.weight from le_max_left ..)
  change ((lookupKey k d.forwarded).result).map (inputWithUnits x)=_
  rw [lookupKey_eq,table,nxt]
  change (if yes then some (units b k.1 k.2 x.weight) else (none : Option ℕ)).map (inputWithUnits x)=
    if yes then some (reweight b k.1 k.2 x) else none
  by_cases h:yes <;> simp [h,equal]

def childReceipts {n b : ℕ} (xs : List (Record n)) (v : Fin xs.length × Key b) (N : ℕ) :=
  ((List.finRange xs.length).filterMap (fun i=>if v.1 ≤ i then receiptAt xs i v.2 else none)).take N

theorem child_receipts {n b : ℕ} (hn : 0<n) (hb : 1<b) (B : ℕ) (xs : List (Record n))
    (fit : ∀x∈xs,recordBound B x) (v : Fin xs.length × Key b) (N : ℕ) :
    childReceipts xs v N=elapsedRows xs v N := by
  let hit:=fun (i : Fin xs.length)=> v.2∈WeightBlocks.hits b xs[i.val]
  let live:=fun (i : Fin xs.length)=> v.2∈(shape (rules n b) (xs.take (i.val+1))).keys
  let row:=fun (i : Fin xs.length)=>reweight b v.2.1 v.2.2 xs[i.val]
  have all (ls : List (Fin xs.length)) :
      ls.filterMap (fun i=>if v.1 ≤ i then receiptAt xs i v.2 else none)=
      (ls.filter (fun i=>decide (v.1 ≤ i ∧ hit i ∧ live i))).map row := by
    induction ls with
    | nil=>rfl
    | cons i ls ih=>
      have actual : receiptAt xs i v.2=if hit i ∧ live i then some (row i) else none:=receipt_at hn hb B xs fit i v.2
      by_cases a:v.1 ≤ i <;> by_cases b:hit i <;> by_cases c:live i <;> simp [a,b,c,actual,ih,List.filter_cons]
  exact congrArg (List.take N) (all _)

end MatchingPTAS.CausalCall
