(** Equal member and former counts keep the two early exits synchronized.
    The second cons cannot overwrite the first group's copied list. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwList
  AguaLPendingBlockPairing AguaLFrontIdGet AguaCheckerSourcePart005
  AguaLPendingIwMembers AguaLPendingIwCheckOne.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwList
  AguaLPendingBlockPairing AguaLFrontIdGet
  AguaLPendingIwMembers.
Module AguaLPendingIwCtorsGo.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma check_block_ctors_go_code :
  lookup AguaCheckerSourceProgram "check_block_ctors_go" = Some AguaCheckerSourceFn0188.
Proof. reflexivity. Qed.
Lemma check_block_ctors_code :
  lookup AguaCheckerSourceProgram "check_block_ctors" = Some AguaCheckerSourceFn0187.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.

Lemma step_old m ptr n widths :
  Old m ptr n widths -> X64Words.eqb n (W 0) = false ->
  exists rest, widths = cell m (add (cell m ptr) (W 3)) :: rest /\
    Old m (add ptr (W 1)) (sub n (W 1)) rest.
Proof.
  intros Rows Nonempty. inversion Rows; subst; [congruence|].
  eexists. split; [reflexivity|eassumption].
Qed.

Theorem go fuel v v0 shape lps nl ptr n formers m values t widths :
  run AguaCheckerSourceProgram fuel "check_block_ctors_go"
    [v;v0;shape;lps;nl;ptr;n;formers;n] m = Ok (values,t) ->
  Old m ptr n widths ->
  Vector t (hd (W 0) values) (hd (W 0) (tl values)) widths.
Proof.
  revert ptr n formers m values t widths.
  induction fuel as [|k IH]; intros ptr n formers m values t widths Run Rows;
    destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_ctors_go_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Result & Final);
    [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0188 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Last. subst sig. rewrite Result. cbn [retVal hd tl].
    inversion Rows; subst; [apply AguaLPendingIwList.empty|congruence]. }
  try rewrite Empty in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [member|err] eqn:Row; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [former|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_ctors_one" ?ps ?heap0] =>
      destruct (run prog fk "check_block_ctors_one" ps heap0) as [[r1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_ctors_go" ?ps ?heap0] =>
      destruct (run prog fk "check_block_ctors_go" ps heap0) as [[r2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "sl_cons" ?ps ?heap0] =>
      destruct (run prog fk "sl_cons" ps heap0) as [[r3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "sl_cons" ?ps ?heap0] =>
      destruct (run prog fk "sl_cons" ps heap0) as [[r4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  destruct (step_old _ _ _ _ Rows Empty) as (rest & -> & Tail).
  destruct (AguaLPendingIwCheckOne.one _ _ _ _ _ _ _ _ _ _ _ Call1) as [Grow Head].
  pose proof (IH _ _ _ _ _ _ rest Call2
    (AguaLPendingIwMembers.keep _ _ _ _ _ Grow Tail)) as Later.
  pose proof (checked_call "check_block_ctors_go" _ _ _ _ _ Call2 eq_refl) as Next.
  pose proof (AguaLPendingIwList.cons _ _ _ _ _ _ _ _ _ Call3
    (keep_row _ _ _ _ Next Head) Later) as Vector0.
  assert (Read : cell m ptr = member) by exact (front_id_ld64 _ _ _ _ Row).
  rewrite Read.
  exact (AguaLPendingIwList.keep _ _ _ _ _
    (checked_call "sl_cons" _ _ _ _ _ Call4 eq_refl) Vector0).
Qed.

Theorem groups fuel v v0 shape ptr n formers nf m values t widths :
  run AguaCheckerSourceProgram fuel "check_block_ctors"
    [v;v0;shape;ptr;n;formers;nf] m = Ok (values,t) ->
  nf = n -> Old m ptr n widths ->
  Vector t (hd (W 0) values) (hd (W 0) (tl values)) widths.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_ctors_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0187 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_lps" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_lps" ps heap0) as [[r1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_ctors_go" ?ps ?heap0] =>
      destruct (run prog fk "check_block_ctors_go" ps heap0) as [[r2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  intros Equal OldRows. subst nf.
  exact (go _ _ _ _ _ _ _ _ _ _ _ _ _ Call2
    (AguaLPendingIwMembers.keep _ _ _ _ _
      (checked_call "block_shape_lps" _ _ _ _ _ Call1 eq_refl) OldRows)).
Qed.

End AguaLPendingIwCtorsGo.
Print Assumptions AguaLPendingIwCtorsGo.go
  AguaLPendingIwCtorsGo.groups.
