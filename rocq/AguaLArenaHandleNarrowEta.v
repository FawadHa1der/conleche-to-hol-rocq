(** Every well-formed narrow input word is the bounded canonical word used
    by the concrete reader lemmas. This excludes shape/tag collisions. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaHandleWords AguaLArenaHandleEta AguaLArenaHandleBitOps.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaHandleWords AguaLArenaHandleEta AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleNarrowEta.
Theorem narrow_field_bounds k (h:handle k) : isWide h=false ->
  0<=tag h<16 /\ 0<=tier h<2 /\ 0<=index h<67108864.
Proof.
  intros Shape; split.
  - unfold tag; rewrite Shape; apply Z.mod_pos_bound; lia.
  - split; [apply handle_tier_bound|].
    pose proof (handle_index_bound k h) as I; now rewrite Shape in I.
Qed.
Local Opaque U W.
Theorem narrow_word_eta k h : U h<hmodulus -> isWide (@decode k h)=false ->
  narrowWord (W (tag (@decode k h))) (W (tier (@decode k h))) (W (index (@decode k h)))=h.
Proof.
  intros Fit Shape; destruct (narrow_field_bounds k (decode h) Shape) as [G [T I]].
  assert (GW:U (W (tag (@decode k h)))=tag (@decode k h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  assert (TW:U (W (tier (@decode k h)))=tier (@decode k h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  assert (IW:U (W (index (@decode k h)))=index (@decode k h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  apply (decode_injective k); [apply narrow_word_fit; rewrite ?GW,?TW,?IW; lia|exact Fit|].
  rewrite decode_narrow_word by (rewrite ?GW,?TW,?IW; lia).
  rewrite GW,TW,IW.
  pose proof (handle_eta k (decode h)) as Eta; now rewrite Shape in Eta.
Qed.
Print Assumptions narrow_word_eta.
End AguaLArenaHandleNarrowEta.
