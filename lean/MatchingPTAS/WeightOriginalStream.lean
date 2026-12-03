import MatchingPTAS.WeightOriginalLookup
import MatchingPTAS.WeightSparseBank

/-! Original labels follow the one-pass state. The transition sees only
its prior table, the next state, and the current input record. The graph
weight function appears only in the correctness statement. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset WeightSparseBank
variable {n b : ℕ}

def keepOriginal (A : OnePass n) (keep : A.State → Finset (Edge n)) (packet : A.State → Packet b n) : OnePass n where
  State:=A.State × List (Record n)
  start:=A.start.map (fun s=>(s,[]))
  step:=fun s r=>(A.step s.1 r).map (fun t=>(t,carryOriginal (keep t) s.2 r))
  finish:=fun s=>PMF.pure (originalWinner (savedWeight s.2) (packet s.1))

theorem keep_original_projects (A : OnePass n) (keep : A.State → Finset (Edge n))
    (packet : A.State → Packet b n) (xs : List (Record n)) :
    let M:=keepOriginal A keep packet
    (M.read M.start xs).map Prod.fst=A.read A.start xs := by
  intro M
  induction xs using List.reverseRecOn with
  | nil=>
    change (A.start.map _).map Prod.fst=A.start
    rw [PMF.map_comp]
    exact PMF.map_id _
  | append_singleton ys x ih=>
    rw [M.read_append,A.read_append,←ih]
    let p : PMF (A.State × List (Record n)):=M.read M.start ys
    let advance (z : A.State × List (Record n)) :=
      (A.step z.1 x).map (fun t=>(t,carryOriginal (keep t) z.2 x))
    change (p.bind advance).map Prod.fst=(p.map Prod.fst).bind (fun s=>A.step s x)
    rw [PMF.map_bind,PMF.bind_map]
    apply congrArg (PMF.bind p)
    funext z
    dsimp only [advance,Function.comp_apply]
    rw [PMF.map_comp]
    exact PMF.map_id _

theorem keep_original_invariant (A : OnePass n) (keep : A.State → Finset (Edge n))
    (packet : A.State → Packet b n) (empty : ∀s∈A.start.support,keep s=∅)
    (grow : ∀s x t,t∈(A.step s x).support → keep t⊆insert x.edge (keep s))
    (P : Record n → Prop) (xs : List (Record n)) (given : ∀x∈xs,P x) :
    let M:=keepOriginal A keep packet
    ∀z∈(M.read M.start xs).support,rowKeys z.2=keep z.1 ∧
      (∀r∈z.2,P r) ∧ (z.2.map Record.edge).Nodup ∧ z.2.length≤(keep z.1).card := by
  intro M
  induction xs using List.reverseRecOn with
  | nil=>
    intro z hz
    obtain ⟨s,hs,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    simp [rowKeys,empty s hs]
  | append_singleton ys x ih=>
    intro z hz
    rw [M.read_append] at hz
    obtain ⟨p,hp,hnext⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨s,hs,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hnext
    obtain ⟨keys,sound,unique,_⟩:=ih (fun y hy=>given y (List.mem_append_left _ hy)) p hp
    have shape:=carry_original_keys (keep s) p.2 x
    rw [keys,Finset.inter_eq_left.mpr (grow p.1 x s hs)] at shape
    exact ⟨shape,carry_original_sound P _ _ _ sound (given x (by simp)),carry_original_rows _ _ _ unique⟩

theorem keep_original_output (A : OnePass n) (keep : A.State → Finset (Edge n))
    (packet : A.State → Packet b n) (empty : ∀s∈A.start.support,keep s=∅)
    (grow : ∀s x t,t∈(A.step s x).support → keep t⊆insert x.edge (keep s))
    (retained : ∀s,∀T∈choices (packet s).keys (lookup (packet s)),T⊆keep s) (G : GraphInput n) :
    (keepOriginal A keep packet).output G =
      (G.uniformOrder.bind (fun xs=>(A.read A.start xs).map packet)).map (originalWinner G.w) := by
  let M:=keepOriginal A keep packet
  unfold OnePass.output
  rw [PMF.map_bind]
  apply on_support_public
  intro xs hx
  have perm:=(G.uniformOrder_support xs).mp hx
  have src (r) (mem:r∈xs) : r∈G.records:=Finset.mem_toList.mp (perm.mem_iff.mp mem)
  let p : PMF (A.State × List (Record n)):=M.read M.start xs
  let finish:=fun s : A.State=>originalWinner G.w (packet s)
  have trueLabels : p.bind M.finish=p.map (finish ∘ Prod.fst):=by
    apply on_support_public
    intro z hz
    obtain ⟨keys,sound,_,_⟩:=keep_original_invariant A keep packet empty grow (fun x=>x∈G.records) xs src z hz
    apply congrArg PMF.pure
    exact original_winner_from_rows G (packet z.1) z.2 sound (fun T h e he=>keys ▸ retained _ _ h he)
  have eq : p.map Prod.fst=A.read A.start xs:=keep_original_projects A keep packet xs
  change p.bind M.finish=((A.read A.start xs).map packet).map (originalWinner G.w)
  exact trueLabels.trans ((PMF.map_comp (p:=p) Prod.fst finish).symm.trans
    ((congrArg (PMF.map finish) eq).trans (PMF.map_comp (p:=A.read A.start xs) packet (originalWinner G.w)).symm))

end MatchingPTAS.WeightBlocks
