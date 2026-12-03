import MatchingPTAS.CausalTerminalFields

/-! Once its marking window closes, a group's stored endpoint set agrees
with its marked edges throughout every later live frame. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

private theorem enter_other_censor (c : CopyCode n k cap b) (g : Fin k) (w : Window k) (fresh : w≠.mark g)
    (f v : Frame n k cap b) (reached : v∈(enterWindow c w f).support) : v.censors[g.val]=f.censors[g.val] := by
  cases w with
  | mark j=>
    obtain ⟨xs,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp reached
    have ne : j.val≠g.val:=fun eq=>fresh (congrArg Window.mark (Fin.ext eq))
    simp [ne]
  | reference j i=>obtain ⟨xs,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp reached;rfl
  | candidates j i | degrees j i | close j i | freeze j i=>
    simp only [enterWindow,PMF.mem_support_pure_iff] at reached;subst v;rfl

private theorem arrival_other_censor (c : CopyCode n k cap b) (g : Fin k) (w : Option (Window k))
    (f : Frame n k cap b) (v : Vector Bool k) (x : Record n) (fresh : otherWindow g (.arrival w x)) :
    (applyPhysical c w f v x).censors[g.val]=f.censors[g.val] := by
  cases w with
  | none=>rfl
  | some w=>
    cases w with
    | mark j=>
      have ne : j.val≠g.val:=fun eq=>fresh (congrArg Window.mark (Fin.ext eq))
      by_cases yes : c.ref j v x <;> simp [applyPhysical,yes,ne]
    | reference | candidates | degrees | freeze | close=>rfl

theorem censor_kept (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k)
    (ops : List (Op (Window k) (Record n))) (h z : FullHistory n k cap b)
    (X : Finset (Fin n)) (old : ∀f,h.current=some f→f.censors[g.val]=X)
    (free : ∀op∈ops,otherWindow g op) (run : z∈(ticketOps c guard D id tab ops h).support) :
    ∀v,z.current=some v→v.censors[g.val]=X := by
  induction ops generalizing h with
  | nil=>simp [ticketOps,fixedOps] at run;subst z;exact old
  | cons op ops ih=>
    have rest:=fun u hu=>free u (List.mem_cons_of_mem op hu)
    cases op with
    | boundary w=>
      obtain ⟨mid,one,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
      apply ih mid _ rest tail
      intro f live
      have proj : mid.current∈(opStep (copyProgram c (PMF.pure h.colors) guard) (.boundary w) h.current).support:=by
        rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨mid,one,rfl⟩
      rw [live] at proj
      cases on : h.current with
      | none=>simp [opStep,copyProgram,on] at proj
      | some s=>
        rw [on] at proj
        obtain ⟨v,step,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp proj
        by_cases pass : guard v <;> simp [pass] at eq
        subst v;exact (enter_other_censor c g w (free _ List.mem_cons_self) s f step).trans (old s on)
    | arrival w x=>
      obtain ⟨mid,one,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
      apply ih mid _ rest tail
      intro f live
      cases on : h.current with
      | none=>simp only [ticketArrival,on,PMF.mem_support_pure_iff] at one;subst mid;contradiction
      | some s=>
        let bits:=promisedVotes c s D id tab x
        let v:=applyPhysical c w s bits x
        have eq : mid=recordEvent h (.arrival w x) [] (some bits) (if guard v then some v else none):=by
          simpa only [ticketArrival,on,PMF.mem_support_pure_iff,bits,promisedVotes,v] using one
        subst mid;change (if guard v then some v else none)=some f at live
        by_cases pass : guard v <;> simp [pass] at live
        subst f;exact (arrival_other_censor c g w s bits x (free _ List.mem_cons_self)).trans (old s on)

theorem mark_censor_until (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (ss : List (Window k×Request))
    (fresh : .mark g∉ss.map Prod.fst) (s out : Position n k cap b) (f v : Frame n k cap b)
    (on : s.1.current=some f) (live : out.1.current=some v) (run : out∈(physicalRequests c guard D id tab ss s).support) :
    v.censors[g.val]=f.censors[g.val] := by
  obtain ⟨p,hp,_,path⟩:=calendar_prefix_witness c guard id tab ss s out run
  exact censor_kept c guard id tab g p.1 s.1 out.1 f.censors[g.val] (by intro a h;rw [on] at h;cases h;rfl)
    (marker_free_tape id ss g fresh s.2 p hp) path v live

end MatchingPTAS.CausalCall
