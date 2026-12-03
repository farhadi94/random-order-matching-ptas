import MatchingPTAS.ResourceSerialFrameWrite

/-! Source-level register evaluation of one fair-word arrival. The gate work
for producing the fair comparison bits is accounted for by fair_serial. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n v cap w t : ℕ} {τ : ℚ}

def voteWork (n k v B C u o : ℕ) :=
  k*(k+2*(n*(3*v))+(10*C+6)*(B+C)+4+(2*(n*(3*v))+2*(2^((u+u)+u)*(4*o))))

def serialArrival (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B C u o q : ℕ)
    (capFit : cap<2^q) (one : Word w) (unit : Record n→ℕ)
    (win : Option (Window a.K)) (s : StoredFrame n a.K cap a.B w) (x : Record n)
    (words : WordTape t) (offset : ℕ) : WithGates (StoredFrame n a.K cap a.B w) :=
  let row (j : Fin a.K):=s.colors[(a.cut (coords j).1).val]
  let code:=a.code (cap:=cap) unit
  let cell:=votedCell a ids B C u o row code.prefixRates s.policies x (votePathBits words offset)
  let scan:=gateStep cell (List.finRange a.K) (Vector.replicate a.K false) 0
  let write:=physicalWrite a ids B C q capFit one unit win s scan.result x
  ⟨write.result,scan.gates+write.gates⟩

theorem serial_arrival (a : ProgramRecipe O I W τ) (ids : n≤2^v) (B C u o q : ℕ)
    (capFit : cap<2^q) (one : Word w) (pos : 0<val one) (unit : Record n→ℕ)
    (win : Option (Window a.K)) (s : StoredFrame n a.K cap a.B w) (x : Record n)
    (words : WordTape t) (offset : ℕ) (fit : recordBound B x)
    (room : ∀j : Fin a.K,storedOk one x.edge s.slots[j.val])
    (thresholds : ∀j,(a.toll j).num.natAbs<2^C ∧ (a.toll j).den<2^C)
    (frozen : ∀j : Fin a.K,∀f,s.policies[j.val]=some f → f.stages<2^u ∧ (∀i : Fin n,f.stamp[i.val]<2^u) ∧
      let p:=clippedChance (suffixChance ((a.code (cap:=cap) unit).prefixRates j) f x.edge)
      p.num.toNat<2^o ∧ p.den<2^o) :
    let code:=a.code (cap:=cap) unit
    let state:=s.denote (val one)
    let job:=serialArrival a ids B C u o q capFit one unit win s x words offset
    job.result.denote (val one)=applyPhysical code win state (fairPath (voteTree code state x) words offset) x ∧
    job.gates≤voteWork n a.K v B C u o+commitCost n a.K v B C w q := by
  intro code state job
  let row (j : Fin a.K):=s.colors[(a.cut (coords j).1).val]
  let cell:=votedCell a ids B C u o row code.prefixRates s.policies x (votePathBits words offset)
  let scan:=gateStep cell (List.finRange a.K) (Vector.replicate a.K false) 0
  have vote:=run_votes a ids unit state row x words offset fit (fun j=>by simp [state,row,StoredFrame.denote]) thresholds frozen
  change scan.result=_ ∧ scan.gates≤voteWork n a.K v B C u o at vote
  have write:=physical_write a ids B C q capFit one pos unit win s scan.result x fit room thresholds
  exact ⟨write.1.trans (by rw [vote.1]),Nat.add_le_add vote.2 write.2⟩

end MatchingPTAS.Resources.Serial
