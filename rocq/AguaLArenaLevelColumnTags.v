(** All four handled level tags use the real count and column observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnBranch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnBranch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnTags.
Definition levelTagsValue m u g t i :=
  if eqb g (W 4) then
    if U (handleGeneralIndex u) <? U (readWord m (tier0 1) (add (W 14) t)) then W 1 else W 0
  else if eqb g (W 1) then levelColumnAt m t i (W 6) 55
  else if eqb g (W 2) then levelColumnAt m t i (W 10) 56
  else if eqb g (W 3) then levelColumnAt m t i (W 12) 57 else W 0.
Local Opaque U W eqb levelColumnParam levelColumnBranch.
Theorem level_column_tags p k s r final : locals s 5=W 0 ->
  step p k levelColumnTags s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\
  locals final 5=levelTagsValue (heap s) (locals s 1) (locals s 6) (locals s 7) (locals s 8) /\
  (forall j,j<>5%nat -> j<>8%nat -> locals final j=locals s j).
Proof.
  intro Zero; unfold levelColumnTags,levelTagsValue; cbn [step evalC evalCmp evalE bind].
  destruct (eqb (locals s 6) (W 4)) eqn:G4; cbn [bind].
  - intro Run; destruct (level_column_param p k s r final Run) as [Signal [Memory [Value Frame]]].
    rewrite Zero in Value; exact (conj Signal (conj Memory (conj Value Frame))).
  - cbn [step evalC evalCmp evalE bind]; destruct (eqb (locals s 6) (W 1)) eqn:G1; cbn [bind].
    + intro Run; destruct (level_column_branch p k (W 6) 55 s r final Run) as [Signal [Memory [Value Frame]]].
      rewrite Zero in Value; split; [exact Signal|split; [exact Memory|split; [exact Value|intros; apply Frame; assumption]]].
    + cbn [step evalC evalCmp evalE bind]; destruct (eqb (locals s 6) (W 2)) eqn:G2; cbn [bind].
      * intro Run; destruct (level_column_branch p k (W 10) 56 s r final Run) as [Signal [Memory [Value Frame]]].
        rewrite Zero in Value; split; [exact Signal|split; [exact Memory|split; [exact Value|intros; apply Frame; assumption]]].
      * cbn [step evalC evalCmp evalE bind]; destruct (eqb (locals s 6) (W 3)) eqn:G3; cbn [bind].
        -- intro Run; destruct (level_column_branch p k (W 12) 57 s r final Run) as [Signal [Memory [Value Frame]]].
           rewrite Zero in Value; split; [exact Signal|split; [exact Memory|split; [exact Value|intros; apply Frame; assumption]]].
        -- cbn [step]; intro Run; injection Run as Signal State; subst r final; split; [reflexivity|split; [reflexivity|split; [exact Zero|auto]]].
Qed.
Print Assumptions level_column_tags.
End AguaLArenaLevelColumnTags.
