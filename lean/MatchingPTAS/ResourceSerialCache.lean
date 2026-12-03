import MatchingPTAS.ResourceSerialCoefficient
import MatchingPTAS.ResourceSerialFilters
import MatchingPTAS.ResourceSerialMatching

namespace MatchingPTAS.Resources.Serial

def setContained {n v} (ids : n≤2^v) (s q : Finset (Edge n)) :=
  checkAll (fun e=>checkEdge ids e (edgeArray q)) (edgeArray s) 0

theorem set_contained {n v} (ids : n≤2^v) (s q : Finset (Edge n)) :
    (setContained ids s q).result=decide (s⊆q) ∧ (setContained ids s q).gates≤s.card*(q.card*(6*v)) := by
  obtain ⟨t,c⟩:=check_all (fun e=>checkEdge ids e (edgeArray q)) (edgeArray s) 0 (q.card*(6*v))
    (fun e _=>by simpa using (check_edge ids e (edgeArray q)).2)
  constructor
  · rw [setContained,t]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,decide_eq_true_eq,(check_edge ids _ _).1,mem_edgeArray]
    rfl
  · simpa [setContained] using c

def setSame {n v} (ids : n≤2^v) (s q : Finset (Edge n)) :=
  let a:=setContained ids s q;let b:=setContained ids q s
  WithGates.mk (a.result && b.result) (a.gates+b.gates+1)

theorem set_same {n v} (ids : n≤2^v) (s q : Finset (Edge n)) (D : ℕ) (hs:s.card≤D) (hq:q.card≤D) :
    (setSame ids s q).result=decide (s=q) ∧ (setSame ids s q).gates≤2*(D*(D*(6*v)))+1 := by
  obtain ⟨a,c⟩:=set_contained ids s q;obtain ⟨b,d⟩:=set_contained ids q s
  constructor
  · simp only [setSame,a,b]
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (le_antisymm_iff (a:=s) (b:=q)).symm
  · unfold setSame;dsimp only
    have h:s.card*(q.card*(6*v))≤D*(D*(6*v)):=by gcongr
    have h':q.card*(s.card*(6*v))≤D*(D*(6*v)):=by gcongr
    omega

def cacheRead {n v} (ids : n≤2^v) (s : Finset (Edge n)) : List (Finset (Edge n)×Bool)→ℕ→WithGates Bool
  | [],spent=>⟨false,spent⟩
  | row::rows,spent=>let same:=setSame ids row.1 s
                     if same.result then ⟨row.2,spent+same.gates⟩ else cacheRead ids s rows (spent+same.gates)

theorem cache_read {n v} (ids : n≤2^v) (s : Finset (Edge n)) (xs : List (Finset (Edge n)×Bool))
    (D spent : ℕ) (hs:s.card≤D) (valid:∀q∈xs,q.1.card≤D) :
    (cacheRead ids s xs spent).result=recalled xs s ∧
    (cacheRead ids s xs spent).gates≤spent+xs.length*(2*(D*(D*(6*v)))+1) := by
  induction xs generalizing spent with
  | nil=>simp [cacheRead,recalled]
  | cons z zs ih=>
    obtain ⟨same,cost⟩:=set_same ids z.1 s D (valid _ List.mem_cons_self) hs
    cases flag:(setSame ids z.1 s).result with
    | true=>
      have yes : decide (z.1=s)=true:=same.symm.trans flag
      have hit:=of_decide_eq_true yes
      constructor
      · simp only [cacheRead,flag,if_true]
        simp [recalled,List.find?_cons,hit]
      · simp only [cacheRead,flag,if_true,List.length_cons,Nat.succ_mul zs.length]
        omega
    | false=>
      have no : decide (z.1=s)=false:=same.symm.trans flag
      have miss : z.1≠s:=of_decide_eq_false no
      obtain ⟨r,b⟩:=ih (spent+(setSame ids z.1 s).gates) (fun a ha=>valid _ (List.mem_cons_of_mem _ ha))
      simp only [cacheRead,flag,Bool.false_eq_true,↓reduceIte]
      refine ⟨?_,b.trans ?_⟩
      · simpa [recalled,List.find?_cons,miss] using r
      · rw [List.length_cons,Nat.succ_mul zs.length];omega

end MatchingPTAS.Resources.Serial
