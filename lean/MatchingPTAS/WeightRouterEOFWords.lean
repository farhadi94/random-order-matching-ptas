import MatchingPTAS.WeightRouterEOFRows
import MatchingPTAS.WeightRouterEOFLower

/-! At EOF the active keys determine one common width for all reported
rational labels. Forming a label uses the original child integer and
its block's signed exponent. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial WeightSparseBank UnknownLength
variable {n b : ℕ}
namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

def exponentLimit := a.keys.foldr (fun k z=>max (exponent k).natAbs z) 0
def outputWidth := (b+indexBits (b^b)+1)+powerWidth b a.exponentLimit

private theorem member_max (ls : List ℕ) (j:ℕ) (mem:j∈ls) : j≤ls.foldr max 0:=by
  induction ls with
  | nil=>simp at mem
  | cons k ls ih=>rcases List.mem_cons.mp mem with rfl|m;exact le_max_left ..;exact (ih m).trans (le_max_right ..)

theorem key_limit (k : Key b) (hk:k∈u.keys) : (exponent k).natAbs≤a.exponentLimit:=by
  have h:=member_max (a.keys.map (fun t=>(exponent t).natAbs)) (exponent k).natAbs (List.mem_map.mpr ⟨k,(a.key_mem _).mpr hk,rfl⟩)
  simpa [exponentLimit,List.foldr_map] using h

theorem limit_bounded (hb:1<b) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (seen:u∈(packets G b A).support) : a.exponentLimit≤B+b:=by
  let q:=G.records.toList
  have ord:q∈G.orders:=(G.mem_orders _).mpr (.refl _)
  have each (k)(mem:k∈a.keys) : (exponent k).natAbs≤B+b:=by
    have eq: (shape (rules n b) q).keys=u.keys:=(keys_eq G q ord).trans (packet_keys G A u seen).symm
    obtain ⟨l,h⟩:=live_exponent_precision B hb q (fun x hx=>fit x (mem_toList.mp hx)) k (eq ▸ (a.key_mem _).mp mem)
    change -((B:ℤ)+b)≤exponent k at l
    change exponent k≤B at h
    omega
  have sum (ks:List (Key b))(h:∀k∈ks,(exponent k).natAbs≤B+b):ks.foldr (fun k z=>max (exponent k).natAbs z) 0≤B+b:=by
    induction ks with
    | nil=>exact Nat.zero_le _
    | cons k ks ih=>exact max_le (h k List.mem_cons_self) (ih (fun l m=>h l (List.mem_cons_of_mem _ m)))
  exact sum a.keys each

def wordOffer (p:Key b×Record n) : WithGates (Word a.outputWidth×Word a.outputWidth) :=
  let z:=offerWords b p.1 (reportedWeight b p.2)
  ⟨(fromNat a.outputWidth (val z.result.1),fromNat a.outputWidth (val z.result.2)),z.gates⟩

theorem word_offer (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support)
    (p:Key b×Record n) (occ:p∈a.reports) : let z:=a.wordOffer p
      labelValue z.result=(rescale b hb p.1 p.2).weight ∧ 0<val z.result.2 ∧
        z.gates≤offerGates b (indexBits (b^b)) a.exponentLimit := by
  intro z
  obtain ⟨key,mem⟩:=(a.reports_mem p.1 p.2).mp occ
  have small:=a.key_limit p.1 key
  let raw:=offerWords b p.1 (reportedWeight b p.2)
  have boundP:powerWidth b (exponent p.1).natAbs≤powerWidth b a.exponentLimit:=by rw [power_width,power_width];gcongr
  have pw₁:indexBits (b^b)+powerWidth b (exponent p.1).natAbs≤a.outputWidth:=by dsimp [outputWidth];omega
  have pw₂:b+powerWidth b (exponent p.1).natAbs≤a.outputWidth:=by dsimp [outputWidth];omega
  have fit₁ : val raw.result.1<2^a.outputWidth:=(val_lt _).trans_le (Nat.pow_le_pow_right (by decide) pw₁)
  have fit₂ : val raw.result.2<2^a.outputWidth:=(val_lt _).trans_le (Nat.pow_le_pow_right (by decide) pw₂)
  have v₁ : val z.result.1=val raw.result.1:=fromNat_val _ _ fit₁
  have v₂ : val z.result.2=val raw.result.2:=fromNat_val _ _ fit₂
  have first:=(packet_rescaling hb hn B G fit A matching u seen).1 _ key _ mem
  have f:=offer_words b (by omega) p.1 (reportedWeight b p.2)
  constructor
  · dsimp only [labelValue];rw [v₁,v₂];exact first
  · refine ⟨v₂.symm ▸ (f.2.1.symm ▸ (labelPair b (by omega) p.1 (val (reportedWeight b p.2))).positiveDen),f.2.2.trans ?_⟩
    dsimp [offerGates];gcongr

end ReportArrays
end MatchingPTAS.WeightBlocks
