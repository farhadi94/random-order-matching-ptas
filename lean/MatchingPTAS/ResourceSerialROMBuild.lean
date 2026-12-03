import MatchingPTAS.ResourceSerialClippedRate
import MatchingPTAS.ResourceSerialTableMemory

namespace MatchingPTAS.Resources.Serial

def paidROM {o} : (u : ℕ)→(Word u→WithGates (Word o))→WithGates (ROM o u)
  | 0,f=>let q:=f .nil;⟨.leaf q.result,q.gates⟩
  | u+1,f=>let a:=paidROM u (fun x=>f (.bit false x));let b:=paidROM u (fun x=>f (.bit true x))
           ⟨.fork a.result b.result,a.gates+b.gates⟩

theorem paid_rom {o} (u : ℕ) (f:Word u→WithGates (Word o)) (H : ℕ) (work:∀x,(f x).gates≤H) :
    (paidROM u f).result=makeROM u (fun x=>(f x).result) ∧ (paidROM u f).gates≤2^u*H:=by
  induction u with
  | zero=>exact ⟨rfl,by simpa [paidROM] using work .nil⟩
  | succ u ih=>
    obtain ⟨la,ca⟩:=ih (fun x=>f (.bit false x)) (fun x=>work _)
    obtain ⟨lb,cb⟩:=ih (fun x=>f (.bit true x)) (fun x=>work _)
    exact ⟨congrArg₂ ROM.fork la lb,(Nat.add_le_add ca cb).trans_eq (by rw [pow_succ];ring)⟩

theorem rewire {w} (o : ℕ) (x : Word w) : resizeWord o x=fromNat o (val x):=by
  induction o generalizing w with
  | zero=>rfl
  | succ o ih=>
    cases x with
    | nil=>simp [resizeWord,fromNat,val,ih]
    | bit z xs=>
      have low:decide ((bit z+2*val xs)%2=1)=z:=by cases z <;> simp [bit]
      have high:(bit z+2*val xs)/2=val xs:=by cases z <;> simp [bit] <;> omega
      simp only [resizeWord,fromNat,val,high,ih];exact congrArg (fun b=>Word.bit b (fromNat o (val xs))) low.symm

/-- Charge every address used by the two public ROMs of rateWords.
The model can generate each leaf independently in its actual order. -/
theorem whole_vote_rom {w} (g : Geometry) (u o l : ℕ) (inc : ℕ→Word w×Word w)
    (width:(l+1)*(g.stages+1)+1≤w)
    (numbers:∀j,ratioWord (inc j)=g.size j ∧ val (inc j).1≤2^l ∧ 0<val (inc j).2 ∧ val (inc j).2≤2^l) :
    let H:=g.stages*(3*(w*(10*(w+w)))+5*w)+(6*w+((2*w+1)*(6*w+w*(6*(w+1)))+2*(w*(6*(w+1)))))
    let p:=fun s a b=>voteRate (fun i=>g.prefix (min i g.stages)) s a b
    ∀numerator : Bool,
    let leaf:=fun (key : Word ((u+u)+u))=>
      let a:=splitWord (u+u) u key;let b:=splitWord u u a.2
      let out:=buildVote inc g.stages (val a.1) (val b.1) (val b.2)
      WithGates.mk (resizeWord o (if numerator then out.result.1 else out.result.2)) out.gates
    (paidROM _ leaf).result=rom3 (w:=u) (o:=o) (fun s a b=>if numerator then (p s a b).num.toNat else (p s a b).den) ∧
      (paidROM _ leaf).gates≤2^((u+u)+u)*H := by
  intro H p field leaf
  have gates (key) : (leaf key).gates≤H:=(build_vote g _ _ _ l inc width numbers).2.2
  obtain ⟨data,fee⟩:=paid_rom _ leaf H gates
  refine ⟨data.trans ?_,fee⟩
  unfold rom3
  congr 1;funext x
  let a:=splitWord (u+u) u x;let b:=splitWord u u a.2
  obtain ⟨n,d,_⟩:=build_vote g (val a.1) (val b.1) (val b.2) l inc width numbers
  dsimp only [leaf];rw [rewire]
  cases field <;> simp only [Bool.false_eq_true,↓reduceIte] <;> exact congrArg (fromNat o) (by first | exact d | exact n)

end MatchingPTAS.Resources.Serial
