(** Checked source execution of the level-list metadata reader preserves
    memory and realizes its count/tag/open-mode model. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelColumnCode
  AguaLArenaLevelColumnHead AguaLArenaLevelColumnBranch AguaLArenaLevelColumnRead AguaLArenaListsColumnCode.
Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelColumnCode
  AguaLArenaLevelColumnHead AguaLArenaLevelColumnBranch AguaLArenaLevelColumnRead AguaLArenaListsColumnCode.
Unset Implicit Arguments.
Module AguaLArenaListsColumnRead.
Local Opaque U W eqb levelColumnBranch.
Theorem lists_column_tail p k s r final : locals s 5=W 0 -> step p k listsColumnTail s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\
  locals final 5=(if levelOpenValue s then if eqb (locals s 6) (W 0)
    then levelColumnAt (heap s) (locals s 7) (locals s 8) (W 40) 58 else W 0 else W 0) /\
  (forall j,j<>5%nat -> locals final j=locals s j).
Proof.
  intros Zero Run; unfold listsColumnTail in Run; cbn [step] in Run.
  destruct (evalC levelColumnOpen s) as [opened|err] eqn:Open; cbn [bind] in Run; [|discriminate].
  rewrite <-(level_column_open s opened Open); destruct opened; cbn [step evalC evalCmp evalE bind] in Run.
  - destruct (eqb (locals s 6) (W 0)) eqn:Tag; cbn [step] in Run.
    + destruct (level_column_branch p k (W 40) 58 s r final Run) as [Signal [Memory [Value Frame]]].
      rewrite Zero in Value; exact (conj Signal (conj Memory (conj Value Frame))).
    + injection Run as Signal State; subst r final.
      exact (conj eq_refl (conj eq_refl (conj Zero (fun j _=>eq_refl)))).
  - injection Run as Signal State; subst r final.
    exact (conj eq_refl (conj eq_refl (conj Zero (fun j _=>eq_refl)))).
Qed.
Theorem lists_column_read p k table s r final : step p k (listsColumnRead table) s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\ locals final 5=listsHasParam table (heap s) (locals s 1) /\
  (forall j,(j<5)%nat -> locals final j=locals s j).
Proof.
  intro Run; unfold listsColumnRead in Run.
  pose proof (level_column_head p k table listsColumnTail s r final Run) as Tail.
  destruct (lists_column_tail p k (levelColumnState table s) r final eq_refl Tail) as [Signal [Memory [Value Frame]]].
  split; [exact Signal|split; [exact Memory|split; [exact Value|]]].
  intros j J; rewrite Frame by lia; apply level_column_head_frame; exact J.
Qed.
Print Assumptions lists_column_read.
End AguaLArenaListsColumnRead.
