(** Checked count/column loads implement the level-column branch exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnBranch.
Local Opaque U W add mul sub evalBin.
Theorem level_column_branch p k ca col s r final :
  step p k (levelColumnBranch ca col) s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\
  locals final 5=(if U (locals s 8) <? U (readWord (heap s) (tier0 1) (add ca (locals s 7)))
    then readWord (heap s) (tierA col (locals s 7)) (locals s 8) else locals s 5) /\
  (forall j,j<>5%nat -> locals final j=locals s j).
Proof.
  cbn [levelColumnBranch levelColumnCheck step evalC evalCmp evalE bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (evalBin BAdd ca (locals s 7)))) as [c|] eqn:Count;
    cbn [bind]; [|discriminate].
  assert (C:readWord (heap s) (tier0 1) (add ca (locals s 7))=c) by
    (unfold readWord,getD; change (getZ (words (heap s) (tier0 1)) (U (add ca (locals s 7)))=Some c) in Count; rewrite Count; reflexivity).
  destruct (U (locals s 8) <? U c) eqn:Within; cbn [step evalE bind].
  - destruct (getZ (words (heap s) (tierA col (locals s 7))) (U (locals s 8))) as [v|] eqn:Column;
      cbn [bind]; [|discriminate].
    intro Run; injection Run as Signal State; subst r final.
    split; [reflexivity|split; [reflexivity|split]].
    + rewrite C,Within; unfold readWord,getD; rewrite Column; reflexivity.
    + intros j J; cbn [setLoc locals]; destruct (Nat.eqb j 5) eqn:E; [apply Nat.eqb_eq in E; contradiction|reflexivity].
  - intro Run; injection Run as Signal State; subst r final.
    split; [reflexivity|split; [reflexivity|split]].
    + rewrite C,Within; reflexivity.
    + auto.
Qed.
Theorem level_column_param p k s r final : step p k levelColumnParam s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\
  locals final 5=(if U (handleGeneralIndex (locals s 1)) <? U (readWord (heap s) (tier0 1) (add (W 14) (locals s 7)))
    then W 1 else locals s 5) /\
  (forall j,j<>5%nat -> j<>8%nat -> locals final j=locals s j).
Proof.
  intro Initial.
  change (step p k (Ite (levelColumnCheck (W 14)) (Assign 5 (Const (W 1))) Skip)
    (setLoc s 8 (handleGeneralIndex (locals s 1)))=Ok (r,final)) in Initial.
  revert Initial.
  cbn [levelColumnCheck step evalC evalCmp evalE bind setLoc heap locals Nat.eqb]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (evalBin BAdd (W 14) (locals s 7)))) as [c|] eqn:Count;
    cbn [bind]; [|discriminate].
  assert (C:readWord (heap s) (tier0 1) (add (W 14) (locals s 7))=c) by
    (unfold readWord,getD; change (getZ (words (heap s) (tier0 1)) (U (add (W 14) (locals s 7)))) with (getZ (words (heap s) (tier0 1)) (U (evalBin BAdd (W 14) (locals s 7)))); rewrite Count; reflexivity).
  destruct (U (handleGeneralIndex (locals s 1)) <? U c) eqn:Within; cbn [step evalE bind];
    intro Run; injection Run as Signal State; subst r final.
  all: split; [reflexivity|split; [reflexivity|split]].
  - rewrite C,Within; reflexivity.
  - intros j J5 J8; cbn [setLoc locals]; destruct (Nat.eqb j 5) eqn:E5; [apply Nat.eqb_eq in E5; contradiction|].
    destruct (Nat.eqb j 8) eqn:E8; [apply Nat.eqb_eq in E8; contradiction|reflexivity].
  - rewrite C,Within; reflexivity.
  - intros j J5 J8; cbn [setLoc locals]; destruct (Nat.eqb j 8) eqn:E8; [apply Nat.eqb_eq in E8; contradiction|reflexivity].
Qed.
Print Assumptions level_column_branch.
Print Assumptions level_column_param.
End AguaLArenaLevelColumnBranch.
