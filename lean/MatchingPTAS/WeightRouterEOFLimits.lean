import MatchingPTAS.WeightRouterEOFWords

/-! Determine the maximum live exponent in a scan of the actual
directory. The starting register contains zero and has width one. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial
variable {b n : ℕ}

def takeMax (old new : PowerRow) :=
  let w:=max old.width new.width
  let x:=fromNat w (val old.word)
  let y:=fromNat w (val new.word)
  let h:=difference x y
  let m:=muxWord h.result.2 x y
  (⟨⟨w,m.result⟩,h.gates+m.gates⟩ : WithGates PowerRow)

theorem take_max (x y : PowerRow) : val (takeMax x y).result.word=max (val x.word) (val y.word) ∧
     (takeMax x y).result.width=max x.width y.width ∧ (takeMax x y).gates=10*max x.width y.width := by
  let w:=max x.width y.width
  let a:=fromNat w (val x.word)
  let d:=fromNat w (val y.word)
  have av:val a=val x.word:=fromNat_val _ _ ((val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
  have dv:val d=val y.word:=fromNat_val _ _ ((val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
  have cmp:=difference_spec a d
  have mux:=muxWord_exact (difference a d).result.2 a d
  refine ⟨?_,rfl,?_⟩
  · change val (muxWord _ a d).result=_
    rw [mux.1];split
    · rename_i h
      exact av.trans (max_eq_left (av ▸ dv ▸ cmp.1.mp h)).symm
    · rename_i h
      exact dv.trans (max_eq_right (av ▸ dv ▸ le_of_not_ge (fun p=>h (cmp.1.mpr p)))).symm
  · change (difference a d).gates+(muxWord _ a d).gates=10*w
    rw [cmp.2.2,mux.2];omega

def absoluteAddress (k:Key b) :=
  let head:=signedExponent k 0
  (⟨⟨_,head.result.mag⟩,head.gates⟩ : WithGates PowerRow)

theorem absolute_address (k:Key b) :
    val (absoluteAddress k).result.word=(exponent k).natAbs := by
  let signed:=(signedExponent k 0).result
  have eq:signed.read=exponent k:=by simpa using (signed_exponent k 0).1
  unfold SignedWord.read at eq
  change val signed.mag=(exponent k).natAbs
  cases sg:signed.neg <;> simp [sg] at eq <;> omega

def scanExponent : List (Key b)→WithGates PowerRow
  | []=>⟨⟨1,zero 1⟩,0⟩
  | k::ks=>
    let tail:=scanExponent ks
    let magnitude:=absoluteAddress k
    let cap:=takeMax tail.result magnitude.result
    ⟨cap.result,tail.gates+magnitude.gates+cap.gates⟩

theorem scan_exponent (keys:List (Key b)) (W C:ℕ) (one:1≤W)
    (w:∀k∈keys,(absoluteAddress k).result.width≤W) (work:∀k∈keys,(absoluteAddress k).gates≤C) :
    let result:=scanExponent keys
    val result.result.word=keys.foldr (fun k z=>max (exponent k).natAbs z) 0 ∧
      result.result.width≤W ∧ result.gates≤keys.length*(C+10*W) := by
  induction keys with
  | nil=>simp [scanExponent,one]
  | cons k ks ih=>
    let tail:=scanExponent ks
    let h:=absoluteAddress k
    let cap:=takeMax tail.result h.result
    obtain ⟨value,width,gates⟩:=ih (fun k hk=>w k (List.mem_cons_of_mem _ hk)) (fun k hk=>work k (List.mem_cons_of_mem _ hk))
    obtain ⟨actual,width',cost⟩:=take_max tail.result h.result
    have mag : val h.result.word=(exponent k).natAbs:=absolute_address k
    have maxWidth: max tail.result.width h.result.width≤W:=max_le width (w k List.mem_cons_self)
    refine ⟨actual.trans (by rw [mag,show val tail.result.word=_ from value,max_comm];rfl),width'.le.trans maxWidth,?_⟩
    change tail.gates+h.gates+cap.gates≤_
    change tail.gates≤ks.length*(C+10*W) at gates
    have ad:h.gates≤C:=work k List.mem_cons_self
    have capG:cap.gates≤10*W:=cost ▸ Nat.mul_le_mul_left 10 maxWidth
    rw [List.length_cons,Nat.succ_mul (n:=ks.length)]
    omega

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

theorem actual_key_width (hb:1<b) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (seen:u∈(packets G b A).support) (k:Key b) (keep:k∈a.keys) : keyWidth k≤B+2*b+2 := by
  let q:=G.records.toList
  have ord:q∈G.orders:=(G.mem_orders _).mpr (.refl _)
  have limits:=live_exponent_precision B hb q (fun x hx=>fit x (mem_toList.mp hx)) k
    (keys_eq G q ord ▸ packet_keys G A u seen ▸ (a.key_mem _).mp keep)
  exact Nat.succ_le_succ ((Nat.log_le_self _ _).trans (block_number_size hb k limits.1 limits.2))

theorem physical_limit (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (seen:u∈(packets G b A).support) :
    let H:=B+2*b+2
    let W:=b+H+(b+1)+1
    let c:=H*(10*(b+H))+25*W+2
    let T:=b*(b+Nat.log b n+1)
    let r:=scanExponent a.keys
    val r.result.word=a.exponentLimit ∧ r.result.width≤W ∧ r.gates≤T*(c+10*W) := by
  intro H W c T r
  have signed (k) (kIn:k∈a.keys) : (absoluteAddress k).result.width≤W ∧ (absoluteAddress k).gates≤c:=by
    have small:=a.actual_key_width hb B G fit A seen k kIn
    have offset:indexBits (k.1.val+1)≤b+1:=by
      have h:=Nat.log_le_self 2 (k.1.val+1)
      have keylt:=k.1.isLt
      unfold indexBits;omega
    have w:b+keyWidth k+indexBits (k.1.val+1)+1≤W:=by dsimp [W,H];omega
    refine ⟨w,(signed_exponent k 0).2.trans ?_⟩
    dsimp [c];gcongr
  have checked:=scan_exponent a.keys W c (by dsimp [W];omega) (fun k h=>(signed k h).1) (fun k h=>(signed k h).2)
  have size:a.keys.length≤T:=by
    change (a.table.map Prod.fst).length≤T
    rw [←List.toFinset_card_of_nodup a.unique,a.keyset,packet_keys G A u seen]
    exact live_count G hn hb
  exact ⟨checked.1,checked.2.1,checked.2.2.trans (Nat.mul_le_mul_right _ size)⟩
end ReportArrays

end MatchingPTAS.WeightBlocks
