(** Shape-aware reconstruction is injective on every 32-bit handle word,
    including the otherwise colliding narrow tag-four and wide cases. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLArenaHandle AguaLArenaHandleFields.
Import AguaLArenaHandle AguaLArenaHandleFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleEta.
Lemma wide_reconstruct x : x/1073741824 mod 2=1 ->
  x/2147483648*2147483648+1073741824+x mod 1073741824=x.
Proof.
  intro Shape; pose proof (Z.div_mod x 1073741824 ltac:(lia)) as D.
  pose proof (Z.div_mod (x/1073741824) 2 ltac:(lia)) as Q.
  rewrite Z.div_div in Q by lia.
  change (1073741824*2) with 2147483648 in Q; rewrite Shape in Q; lia.
Qed.
Lemma narrow_reconstruct x : x/1073741824 mod 2=0 ->
  x/2147483648*2147483648+(x/67108864 mod 16)*67108864+x mod 67108864=x.
Proof.
  intro Shape; pose proof (Z.div_mod x 67108864 ltac:(lia)) as D.
  pose proof (Z.div_mod (x/67108864) 16 ltac:(lia)) as Q.
  pose proof (Z.div_mod (x/1073741824) 2 ltac:(lia)) as R.
  rewrite Z.div_div in Q,R by lia.
  change (67108864*16) with 1073741824 in Q.
  change (1073741824*2) with 2147483648 in R; rewrite Shape in R; lia.
Qed.
Theorem handle_eta k (h:handle k) :
  (if isWide h then wide (tier h) (index h) else narrow (tag h) (tier h) (index h))=h.
Proof.
  apply value_injective; destruct (isWide h) eqn:Shape.
  - unfold wide; rewrite value_H; unfold tier,index; rewrite Shape.
    assert (Bit:value h/1073741824 mod 2=1).
    { unfold isWide in Shape; apply Z.eqb_eq,Shape. }
    rewrite (wide_reconstruct (value h) Bit); apply Z.mod_small,value_range.
  - unfold narrow; rewrite value_H; unfold tag,tier,index; rewrite Shape.
    assert (Bit:value h/1073741824 mod 2=0).
    { unfold isWide in Shape; apply Z.eqb_neq in Shape.
      pose proof (Z.mod_pos_bound (value h/1073741824) 2 ltac:(lia)); lia. }
    rewrite (narrow_reconstruct (value h) Bit); apply Z.mod_small,value_range.
Qed.
Theorem handle_fields_ext k (h j:handle k) : isWide h=isWide j -> tag h=tag j ->
  tier h=tier j -> index h=index j -> h=j.
Proof.
  intros Shape Tag Tier Index; rewrite <-(handle_eta k h),<-(handle_eta k j),Shape,Tag,Tier,Index; reflexivity.
Qed.
Print Assumptions handle_fields_ext.
End AguaLArenaHandleEta.
