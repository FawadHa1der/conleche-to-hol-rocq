(** Complete original inline hasParam reader, including the short-circuit
    scratch-open guard and exact memory/input-local preservation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnHead AguaLArenaLevelColumnTags.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnHead AguaLArenaLevelColumnTags.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnRead.
Definition levelOpenValue s := eqb (locals s 7) (W 0) || negb (eqb (readWord (heap s) (tier0 1) (W 1)) (W 0)).
Local Opaque U W eqb levelColumnTags.
Lemma level_column_open s b : evalC levelColumnOpen s=Ok b -> b=levelOpenValue s.
Proof.
  unfold levelColumnOpen,levelOpenValue; cbn [evalC evalCmp evalE bind].
  destruct (eqb (locals s 7) (W 0)); cbn [bind orb]; [intro E; injection E; auto|].
  unfold ld64,checked; destruct (getZ (words (heap s) (tier0 1)) (U (W 1))) as [v|] eqn:Read;
    cbn [bind]; [|discriminate].
  unfold readWord,getD; rewrite Read; intro E; injection E; auto.
Qed.
Theorem level_column_tail p k s r final : locals s 5=W 0 -> step p k levelColumnTail s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\
  locals final 5=(if levelOpenValue s then levelTagsValue (heap s) (locals s 1) (locals s 6) (locals s 7) (locals s 8) else W 0) /\
  (forall j,j<>5%nat -> j<>8%nat -> locals final j=locals s j).
Proof.
  intros Zero Run; unfold levelColumnTail in Run; cbn [step] in Run.
  destruct (evalC levelColumnOpen s) as [opened|err] eqn:Open; cbn [bind] in Run; [|discriminate].
  rewrite <-(level_column_open s opened Open); destruct opened.
  - exact (level_column_tags p k s r final Zero Run).
  - cbn [step] in Run; injection Run as Signal State; subst r final.
    split; [reflexivity|split; [reflexivity|split; [exact Zero|auto]]].
Qed.
Theorem level_column_read p k table s r final : step p k (levelColumnRead table) s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\ locals final 5=levelHasParam table (heap s) (locals s 1) /\
  (forall j,(j<5)%nat -> locals final j=locals s j).
Proof.
  intro Run; unfold levelColumnRead in Run.
  pose proof (level_column_head p k table levelColumnTail s r final Run) as Tail.
  destruct (level_column_tail p k (levelColumnState table s) r final eq_refl Tail) as [Signal [Memory [Value Frame]]].
  split; [exact Signal|split; [exact Memory|split; [exact Value|]]].
  intros j J; rewrite Frame by lia; apply level_column_head_frame; exact J.
Qed.
Print Assumptions level_column_read.
Theorem level_column_then p k table tail s r final : step p k (Seq (levelColumnRead table) tail) s=Ok (r,final) ->
  exists mid,heap mid=heap s /\ locals mid 5=levelHasParam table (heap s) (locals s 1) /\
    (forall j,(j<5)%nat -> locals mid j=locals s j) /\ step p k tail mid=Ok (r,final).
Proof.
  cbn [step]; destruct (step p k (levelColumnRead table) s) as [[signal mid]|err] eqn:Read;
    cbn [bind]; [|discriminate].
  destruct (level_column_read p k table s signal mid Read) as [Signal [Memory [Value Frame]]]; subst signal.
  cbn [bind]; intro Tail; exists mid; exact (conj Memory (conj Value (conj Frame Tail))).
Qed.
Print Assumptions level_column_then.
End AguaLArenaLevelColumnRead.
