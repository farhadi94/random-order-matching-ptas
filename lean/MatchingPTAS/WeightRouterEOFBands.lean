import MatchingPTAS.WeightMergeOrder

/-! Greedy matching is unaffected by changes of row order in a
matching of equal-priority edges. This version handles all the
priority levels of a sorted report at once. -/
namespace MatchingPTAS.WeightMerge
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable (ends : E→Finset V)

theorem greedy_replace_tail (front s t : List E) (eq : greedy ends s=greedy ends t) :
    greedy ends (front++s)=greedy ends (front++t) := by
  induction front with
  | nil=>exact eq
  | cons e xs ih=>simp only [List.cons_append,greedy,ih]

def bandAt (j : ℤ) (xs : List (E×ℤ)) := xs.filter (fun p=>p.2=j)
def afterBand (j : ℤ) (xs : List (E×ℤ)) := xs.filter (fun p=>p.2≠j)

theorem split_lowest (xs : List (E×ℤ)) (j : ℤ) (order:xs.Pairwise (fun x y=>x.2≤y.2))
    (low:∀x∈xs,j≤x.2) : bandAt j xs++afterBand j xs=xs := by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>
    obtain ⟨head,ordered⟩:=List.pairwise_cons.mp order
    have bound : j≤p.2:=low p List.mem_cons_self
    by_cases ej:p.2=j
    · simpa [bandAt,afterBand,ej] using congrArg (List.cons p) (ih ordered (fun x hx=>low _ (List.mem_cons_of_mem _ hx)))
    · have gt (x) (inxs:x∈xs) : x.2≠j:=by have h:=head x inxs;omega
      have band : bandAt j xs=[]:=List.filter_eq_nil_iff.mpr (fun x hx=>by simpa using gt x hx)
      have rest : afterBand j xs=xs:=List.filter_eq_self.mpr (fun x hx=>by simpa using gt x hx)
      simp only [bandAt] at band
      simp only [afterBand] at rest
      simp [bandAt,afterBand,ej,band,rest]
      exact fun a b ab=>gt (a,b) ab

private theorem sorted_report_greedy_aux (fuel:ℕ) (xs ys : List (E×ℤ)) (perm : xs.Perm ys)
    (ordX:xs.Pairwise (fun x y=>x.2≤y.2)) (ordY:ys.Pairwise (fun x y=>x.2≤y.2))
    (bands:∀j,let bs:=(bandAt j xs).map Prod.fst
      bs.Nodup ∧ IsMatching ends bs.toFinset) (size:xs.length≤fuel) :
    greedy ends (xs.map Prod.fst)=greedy ends (ys.map Prod.fst) := by
  induction fuel generalizing xs ys with
  | zero=>
    have h:xs=[]:=by simpa using size
    subst xs
    have empty:ys=[]:=by simpa using perm.length_eq.symm
    rw [empty]
  | succ fuel ih=>
    cases xs with
    | nil=>
      have empty:ys=[]:=by simpa using perm.length_eq.symm
      rw [empty]
    | cons p xs=>
      let source:=p::xs
      let j:=p.2
      have first:=List.pairwise_cons.mp ordX
      have low (x) (mem:x∈source):j≤x.2:=by rcases List.mem_cons.mp mem with rfl|h;exact le_rfl;exact first.1 x h
      have ex:=split_lowest source j ordX low
      have ey:=split_lowest ys j ordY (fun x hx=>low _ (perm.mem_iff.mpr hx))
      have tailP: (afterBand j source).Perm (afterBand j ys):=perm.filter _
      have shorter : (afterBand j source).length<source.length:=by
        have occur : p∈bandAt j source:=List.mem_filter.mpr ⟨List.mem_cons_self,by simp [j]⟩
        have a:=List.length_pos_of_mem occur
        have d:=congrArg List.length ex
        rw [List.length_append] at d
        omega
      have rest (h : ℤ) : let bs:=(bandAt h (afterBand j source)).map Prod.fst
          bs.Nodup ∧ IsMatching ends bs.toFinset := by
        by_cases same:h=j
        · subst h
          have nil : bandAt j (afterBand j source)=[]:=by
            apply List.filter_eq_nil_iff.mpr
            intro x hx
            have d:= (List.mem_filter.mp hx).2
            simpa using d
          simp [nil,IsMatching]
        · have eq : bandAt h (afterBand j source)=bandAt h source:=by
            unfold bandAt afterBand
            rw [List.filter_filter]
            apply List.filter_congr
            intro x hx
            by_cases hit:x.2=h <;> simp_all
          rw [eq];exact bands h
      have recurse:=ih (afterBand j source) (afterBand j ys) tailP
        (ordX.sublist (List.filter_sublist ..)) (ordY.sublist (List.filter_sublist ..)) rest (by have sz:source.length≤fuel+1:=size;omega)
      have front : ((bandAt j source).map Prod.fst).Perm ((bandAt j ys).map Prod.fst):=(perm.filter _).map _
      have spec:=bands j
      change greedy ends (source.map Prod.fst)=_
      conv_lhs=>rw [←ex,List.map_append]
      conv_rhs=>rw [←ey,List.map_append]
      exact (greedy_replace_tail ends _ _ _ recurse).trans
        (greedy_band_permutation ends _ front spec.1 spec.2)

theorem sorted_report_greedy (xs ys : List (E×ℤ)) (perm : xs.Perm ys)
    (ordX:xs.Pairwise (fun x y=>x.2≤y.2)) (ordY:ys.Pairwise (fun x y=>x.2≤y.2))
    (bands:∀j,let bs:=(bandAt j xs).map Prod.fst
      bs.Nodup ∧ IsMatching ends bs.toFinset) :
    greedy ends (xs.map Prod.fst)=greedy ends (ys.map Prod.fst) := by
  exact sorted_report_greedy_aux ends xs.length xs ys perm ordX ordY bands le_rfl

end MatchingPTAS.WeightMerge
