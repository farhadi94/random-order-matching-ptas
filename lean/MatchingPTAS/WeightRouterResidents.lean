import MatchingPTAS.WeightRouterEOFRecovery
import MatchingPTAS.ResourceScratchPool

/-! The labels that can survive or be reported by an actual rounded child.
The list includes transient references, the full-input buffer, and every
horizon child, including those that will never be selected. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset Resources UnknownLength
variable {n:ℕ}

structure ResidentPlan {A:Labeled n} (D:ChildArrayDecoder A) where
  ids : A.core.State→List (Edge n)
  limit : ℕ
  start : ∀s∈A.core.start.support,ids s=[]
  step : ∀s (x:Record n),∀y∈(A.core.step s x).support,∀e∈ids y,e=x.edge ∨ e∈ids s
  selected : ∀s,∀x∈D.rows s,x.edge∈ids s
  size : ∀xs,∀s∈(A.core.read A.core.start xs).support,(ids s).length≤limit

private theorem work_eq {cap} (x:WorkSlot n cap):workRows x=(fields x).buf.rows:=by cases x <;> rfl

theorem pool_satisfies {k cap b} (f:Frame n k cap b) (P:Edge n→Prop) :
    (∀e∈pool f,P e) ↔ AllRows (fun x=>P x.edge) f := by
  constructor
  · intro all i
    constructor
    · intro x hx
      exact all x.edge (List.mem_map.mpr ⟨x,List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hx⟩),rfl⟩)
    · intro x hx
      exact all x.edge (List.mem_map.mpr ⟨x,List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,(work_eq _).symm ▸ hx⟩),rfl⟩)
  · intro all e he
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp a
      exact (all j).1 x hj
    · obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp b
      exact (all j).2 x (work_eq _ ▸ hj)

def attachedIds {k cap b} (f:Option (Frame n k cap b)) := f.elim [] pool

private theorem fair_preserve {k cap b c} (code:CopyCode n k cap b) (guard:Frame n k cap b→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) b) c) (t:ℕ) (P:Edge n→Prop)
    (o:Op (Window k) (Record n)) (s:Option (Frame n k cap b)) (old:∀e∈attachedIds s,P e)
    (arrived:∀w x,o=.arrival w x→P x.edge) :
    Supported (fun z=>∀e∈attachedIds z,P e) ((frameAction code guard o s).fairLaw t) := by
  intro z h
  have supp:=CoinPlan.fair_support t (frameAction code guard o s) h
  rw [frameAction_law code guard colors.law] at supp
  have check (f:Frame n k cap b) (holds:AllRows (fun x=>P x.edge) f) :
      ∀e∈attachedIds (if guard f then some f else none),P e:=by
    split
    · exact (pool_satisfies f P).mpr holds
    · simp [attachedIds]
  cases s with
  |none=>cases o <;> obtain rfl:=(PMF.mem_support_pure_iff _ _).mp supp <;> simp [attachedIds]
  |some s=>
    have ok:AllRows (fun x=>P x.edge) s:=(pool_satisfies s P).mp old
    cases o with
    |boundary w=>
      obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp supp
      exact check _ (entry_rows code w s ok u hu)
    |arrival w x=>
      obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp supp
      obtain ⟨votes,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hu
      exact check _ (arrival_rows code w s ok votes x (arrived w x rfl))

def fairResidents {k cap b c} (code:CopyCode n k cap b) (guard:Frame n k cap b→Bool)
    (colors:CoinPlan (Vector (Finset (Fin n)) b) c) (ss:List (Window k×Request)) (N t:ℕ) :
    ResidentPlan (fairRows code guard colors ss N t) where
  ids:=fun s=>attachedIds s.2
  limit:=2*k*cap
  start:=by
    intro s hs
    have cert:=fair_prefix_support code guard colors ss N t [] hs
    have initial:=known_frame_provenance guard code colors.law (drawPlan N ss) [] s cert
    cases h:s.2 with
    |none=>rfl
    |some f=>
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      exact (pool_satisfies f (fun _=>False)).mpr (by simpa using initial f h) x hx
  step:=by
    intro s x y hy
    let P:=fun e:Edge n=>e=x.edge ∨ e∈attachedIds s.2
    let ok:=fun (z:Option (Frame n k cap b))=>∀e∈attachedIds z,P e
    let pr:=fairProgram code guard colors t
    have en (w z) (mem:ok z):Supported ok (pr.enter w z):=fair_preserve code guard colors t P _ z mem (by simp)
    have one:Supported ok (pr.offer (s.1.current.map Prod.fst) s.2 x):=fair_preserve code guard colors t P _ s.2
      (fun _ seen=>Or.inr seen) (by intro w z eq;cases eq;exact Or.inl rfl)
    change y∈(PMF.map (fun z=>((afterOne s.1).2,z))
      (atEntries pr.enter (pr.offer (s.1.current.map Prod.fst) s.2 x) (afterOne s.1).1)).support at hy
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hy
    exact atEntries_preserves ok pr.enter en _ _ one _ hz
  selected:=by
    intro s x h
    change x∈frameRows code s.2 at h
    cases eq:s.2 with
    |none=>simp [eq,frameRows] at h
    |some f=>
      rw [eq] at h
      have hx:= (List.mem_filter.mp (List.mem_dedup.mp h)).1
      exact List.mem_map.mpr ⟨x,List.mem_append_left _ hx,rfl⟩
  size:=by
    intro xs s _
    cases eq:s.2 with
    | none=>exact Nat.zero_le _
    | some f=>exact pool_length f

def noResidents (W:ℕ) : ResidentPlan (archiveRows (fun (_:Bank n 0 0) _ _=>false) (fun _=>1) 0 0) where
  ids:=fun _=>[]
  limit:=0
  start:=by simp
  step:=by simp
  size:=by simp
  selected:=by intro s x h;simp [archiveRows,chosenRows,retained] at h

private theorem draw_mem {d:ℕ} {F:Fin d→Type} (p:∀i,PMF (F i)) (y:∀i,F i) (h:y∈(drawFamily F p).support) (j:Fin d) :
    y j∈(p j).support:=by
  have k: (drawFamily F p).map (fun z=>z j)=p j:=by
    rw [←PMF.bind_pure_comp];exact (draw_coordinate F p j PMF.pure).trans (PMF.bind_pure _)
  rw [←k];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,h,rfl⟩

def bankResidents {d:ℕ} (kids:Fin d→Labeled n) (H:Fin d→ℕ) (pick:ℕ→Fin d) (cap L W:ℕ)
    (D:∀i,ChildArrayDecoder (kids i)) (r:∀i,ResidentPlan (D i)) :
    ResidentPlan (bankRows kids H pick cap L W D) where
  ids:=fun s=>s.buf.map Record.edge++(List.finRange d).flatMap (fun i=>(r i).ids (s.branch i))
  limit:=cap+∑i,(r i).limit
  start:=by
    intro s h
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    have each (i:Fin d):(r i).ids (z i)=[]:=(r i).start _ (draw_mem _ _ hz i)
    simp [each]
  step:=by
    intro s x y hy e seen
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hy
    rcases List.mem_append.mp seen with buf|branch
    · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp buf
      by_cases writable:s.count<cap
      · rw [bufferNext,if_pos writable,List.mem_append,List.mem_singleton] at hr
        exact hr.elim (fun old=>Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨r,old,rfl⟩))) (fun eq=>Or.inl (congrArg Record.edge eq))
      · rw [bufferNext,if_neg writable] at hr
        exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
    · obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp branch
      have draw:=draw_mem _ _ hz j
      have lift (ok:e∈(r j).ids (s.branch j)) : e∈s.buf.map Record.edge++(List.finRange d).flatMap (fun i=>(r i).ids (s.branch i)):=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,ok⟩)
      by_cases read:s.count<H j
      · rw [if_pos read] at draw
        exact ((r j).step _ x _ draw _ hj).imp_right lift
      · rw [if_neg read] at draw
        exact Or.inr (lift ((PMF.mem_support_pure_iff _ _).mp draw ▸ hj))
  selected:=by
    intro s x chosen
    change x∈(if s.count≤cap then chosenRows s.buf (bufferAnswer L W s.buf) else _) at chosen
    by_cases use:s.count≤cap
    · rw [if_pos use] at chosen
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x,(List.mem_filter.mp (List.mem_dedup.mp chosen)).1,rfl⟩)
    · rw [if_neg use] at chosen
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pick s.count,List.mem_finRange _,(r _).selected _ x chosen⟩)
  size:=by
    intro xs s live
    let fs:=fun i=>(kids i).core
    have path:s∈(bankRead fs H cap xs).support:=live
    have buf:s.buf.length≤cap:=by rw [(bank_shape fs H cap xs s path).2,List.length_take];exact min_le_left ..
    have each (i:Fin d):((r i).ids (s.branch i)).length ≤ (r i).limit:=by
      have eq:(bankRead fs H cap xs).map (fun s=>s.branch i)=(fs i).read (fs i).start (xs.take (H i)):=
        (bank_coordinate fs H cap xs i (fun _ _ y=>PMF.pure y)).trans (PMF.bind_pure _)
      apply (r i).size (xs.take (H i))
      rw [←eq];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,path,rfl⟩
    simp only [List.length_append,List.length_map,List.length_flatMap]
    apply Nat.add_le_add buf
    simpa only [Function.comp_def,← List.ofFn_eq_map,List.sum_ofFn] using Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin d) _=>each i)
end MatchingPTAS.WeightBlocks
