import MatchingPTAS.ResourceSerialPermission
import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceTreeWidth

/-! A table on three short stage numbers implements the exact rational
bias used by each frozen vote. Its address width is logarithmic in the
number of stages, independently of the precision of the stored prices. -/
namespace MatchingPTAS.Resources.Serial
variable {n v w : ℕ}

def readVectorCell {A : Type} (ids : n≤2^v) (values : Vector A n) (i : Fin n) (dummy : A) : WithGates A :=
  let rows:=(List.finRange n).map (fun j=>(j,values[j.val]))
  let result:=find (vertexKey ids i) (fun r : Fin n×A=>vertexKey ids r.1) rows 0
  ⟨(result.result.map Prod.snd).getD dummy,result.gates⟩

theorem read_vector_cell {A : Type} (ids : n≤2^v) (values : Vector A n) (i : Fin n) (dummy : A) :
    (readVectorCell ids values i dummy).result=values[i.val] ∧ (readVectorCell ids values i dummy).gates≤n*(3*v) := by
  let rows:=(List.finRange n).map (fun (j : Fin n)=>(j,values[j.val]))
  let has:=fun r : Fin n×A=>decide (r.1=i)
  obtain ⟨value,cost⟩:=find_spec (vertexKey ids i) (fun r : Fin n×A=>vertexKey ids r.1) rows 0
  have key (j : Fin n) : val (vertexKey ids j)=j.val:=fromNat_val _ _ (j.isLt.trans_le ids)
  have repr (r : Fin n×A) : decide (val (vertexKey ids r.1)=val (vertexKey ids i))=has r:=by
    simp only [key,has,Fin.val_inj]
  simp_rw [repr] at value
  have present : (i,values[i.val])∈rows:=List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have found : (rows.find? has).isSome:=List.find?_isSome.mpr ⟨_,present,by simp [has]⟩
  obtain ⟨z,eq⟩:=Option.isSome_iff_exists.mp found
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp (List.mem_of_find?_eq_some eq)
  have pass:=List.find?_some (p:=has) eq
  have atIndex : j=i:=of_decide_eq_true pass
  subst j
  constructor
  · change ((find (vertexKey ids i) (fun r : Fin n×A=>vertexKey ids r.1) rows 0).result.map Prod.snd).getD dummy=_
    rw [value,eq];rfl
  · simpa [readVectorCell,rows] using cost

def voteRate (rates : ℕ→ℚ) (s lo hi : ℕ) : ℚ :=
  clippedChance (if s≤lo ∧ s≤hi then 1 else min 1 (rates (min s (min lo hi+1))))

def rateWords (rates : ℕ→ℚ) (u o : ℕ) (s lo hi : Word u) : WithGates (Word o×Word o) :=
  let num:=fun i x y=>(voteRate rates i x y).num.toNat
  let den:=fun i x y=>(voteRate rates i x y).den
  let key:=join s (join lo hi)
  let a:=readROM (rom3 (o:=o) num) key
  let b:=readROM (rom3 (o:=o) den) key
  ⟨(a.result,b.result),a.gates+b.gates⟩

def readVoteRate (ids : n≤2^v) (rates : ℕ→ℚ) (s : Departure n) (e : Edge n) (u o : ℕ) :=
  let a:=readVectorCell ids s.stamp e.lo 0
  let b:=readVectorCell ids s.stamp e.hi 0
  let q:=rateWords rates u o (fromNat u s.stages) (fromNat u a.result) (fromNat u b.result)
  WithGates.mk q.result (a.gates+b.gates+q.gates)

theorem read_vote_rate (ids : n≤2^v) (rates : ℕ→ℚ) (s : Departure n) (e : Edge n) (u o : ℕ)
    (stage : s.stages<2^u) (small : ∀i : Fin n,s.stamp[i.val]<2^u)
    (num : (clippedChance (suffixChance rates s e)).num.toNat<2^o)
    (den : (clippedChance (suffixChance rates s e)).den<2^o) :
    let r:=readVoteRate ids rates s e u o
    let p:=clippedChance (suffixChance rates s e)
    (val r.result.1,val r.result.2)=(p.num.toNat,p.den) ∧
      r.gates≤2*(n*(3*v))+2*(2^((u+u)+u)*(4*o)) := by
  obtain ⟨l,lc⟩:=read_vector_cell ids s.stamp e.lo 0
  obtain ⟨h,hc⟩:=read_vector_cell ids s.stamp e.hi 0
  let x:=fromNat u s.stages
  let y:=fromNat u s.stamp[e.lo.val]
  let z:=fromNat u s.stamp[e.hi.val]
  have fee : voteRate rates (val x) (val y) (val z)=clippedChance (suffixChance rates s e) := by
    simp only [x,y,z,fromNat_val _ _ stage,fromNat_val _ _ (small e.lo),fromNat_val _ _ (small e.hi),voteRate,suffixChance]
  obtain ⟨av,ac⟩:=rom_three (o:=o) (fun i a b=>(voteRate rates i a b).num.toNat) x y z (by rwa [fee])
  obtain ⟨bv,bc⟩:=rom_three (o:=o) (fun i a b=>(voteRate rates i a b).den) x y z (by rwa [fee])
  dsimp only;rw [fee] at av bv
  simp only [readVoteRate,l,h,rateWords]
  exact ⟨Prod.ext av bv,(Nat.add_le_add (Nat.add_le_add lc hc) (Nat.add_le_add ac bc)).trans_eq (by ring)⟩

end MatchingPTAS.Resources.Serial
