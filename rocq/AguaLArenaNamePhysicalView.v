(** The name graph's successful views equal concrete memory readback,
    including decoded tier/index guards and the full pooled byte component. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleBitOps
  AguaLArenaHandleNarrowEta AguaLArenaLevelPhysical AguaLArenaNameGraph AguaLArenaNamePhysical.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta
  AguaLArenaNameGraph AguaLArenaNamePhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePhysicalView.
Definition physicalNameView m h :=
  if U h <? hmodulus then
    let d:=@decode NameKind h in
    if negb (isWide d) && ((tier d =? 0) || negb (eqb (readWord m (tier0 1) (W 1)) (W 0))) then
      physicalNameNode m (W (tier d)) (tag d) (W (index d))
    else None
  else None.
Local Opaque U W.
Theorem observed_name_tier graph m t : NameObserved graph m -> U t<2 ->
  NameTierObserved (nameRowsAt graph (U t)) m t.
Proof.
  intros [_ [P S]] T; destruct (AguaLArenaLevelPhysical.tier_word_cases t T) as [E|E]; subst t; [exact P|exact S].
Qed.
Theorem name_view_physical graph m h node : NameObserved graph m ->
  nameView graph h=Some node -> physicalNameView m h=Some node.
Proof.
  intros Obs View; unfold nameView in View; unfold physicalNameView; rewrite (proj1 Obs).
  destruct (U h <? hmodulus) eqn:Fit; [|discriminate].
  destruct (isWide (@decode NameKind h)) eqn:Shape; cbn [negb andb] in View |- *; [discriminate|].
  destruct ((tier (@decode NameKind h) =? 0) || nameScratchOpen graph) eqn:Open; [|discriminate].
  destruct (narrow_field_bounds NameKind (decode h) Shape) as [G [T I]].
  assert (TW:U (W (tier (@decode NameKind h)))=tier (@decode NameKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  assert (IW:U (W (index (@decode NameKind h)))=index (@decode NameKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  apply (name_node_physical (nameRowsAt graph (tier (@decode NameKind h))) m
    (W (tier (@decode NameKind h))) (tag (@decode NameKind h)) (W (index (@decode NameKind h))) node).
  - pose proof (observed_name_tier graph m (W (tier (@decode NameKind h))) Obs ltac:(rewrite TW; lia)) as Rows.
    now rewrite TW in Rows.
  - now rewrite IW.
Qed.
Print Assumptions name_view_physical.
End AguaLArenaNamePhysicalView.
