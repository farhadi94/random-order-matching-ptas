import MatchingPTAS.ResourceSerialBoundary
import MatchingPTAS.ResourceOuterColors

/-! The saved representation starts with empty retained rows, zero loads and
the same sampled colors as the programmed lottery. Only the fresh bits of a
vertex-color row are read when preparing its endpoint list. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {n k cap b w t O : ℕ}

def emptyStored (colors : Vector (Vertices n) b) : StoredFrame n k cap b w :=
  ⟨colors,Vector.replicate k ⟨[],by simp⟩,Vector.replicate k (.live [] (by simp)),
    Vector.replicate k none,Vector.replicate k (.frozen (emptySnap n w))⟩

theorem empty_stored (colors : Vector (Vertices n) b) (D : ℕ) :
    (emptyStored (k:=k) (cap:=cap) (w:=w) colors).denote D=
      emptyFrame (colors.map fun row=>row.rows.toFinset) := by
  simp [emptyStored,StoredFrame.denote,emptyFrame,StoredSlot.denote,empty_snap]

def colorList (size : ℕ) (bits : Fin size→Bool) : Vertices size :=
  ⟨(List.finRange size).filter bits,(List.nodup_finRange size).filter bits⟩

def storedOuter (time : Fin O→ℕ) (positions : Vector (Fin O×ℕ) b) (sample : List (ColorBlock n)) :=
  Vector.ofFn fun j : Fin b=>
    let p:=positions[j.val]
    let row:=sample[p.1.val]?.getD ([],fun _=>false)
    let bit:=if p.2<time p.1 then row.1[p.2]?.getD (fun _=>false) else row.2
    colorList n bit

theorem packed_rows (time : Fin O→ℕ) (positions : Vector (Fin O×ℕ) b) (sample : List (ColorBlock n)) :
    (storedOuter time positions sample).map (fun row=>row.rows.toFinset)=storeOuterRows n time positions sample := by
  apply Vector.ext;intro i hi
  ext v;simp [storedOuter,colorList,storeOuterRows]

theorem initialized (time : Fin O→ℕ) (index : Vector (Fin O×ℕ) (colorCount time)) (words : WordTape t) (off D : ℕ) :
    let sample:=fairPath (lotteryTree n ((List.finRange O).map time)) words off
    (emptyStored (k:=k) (cap:=cap) (w:=w) (storedOuter time index sample)).denote D=
      emptyFrame (fairPath (packedColorTree n time index) words off) := by
  intro sample
  rw [empty_stored,packed_rows]
  simp only [packedColorTree,path_lift,fair_path_map,sample]

end MatchingPTAS.Resources.Serial
