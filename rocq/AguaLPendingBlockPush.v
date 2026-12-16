(** Unsigned increments at the actual former, constructor and recursor
    pushes. Every recursive constructor group is identified by its
    concrete reads and invocations, even if other heap cells change. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart010.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockPush.

Lemma cons_block_inds_code :
  lookup AguaCheckerSourceProgram "cons_block_inds" = Some AguaCheckerSourceFn0346.
Proof. reflexivity. Qed.
Lemma cons_sum_ctors_code :
  lookup AguaCheckerSourceProgram "cons_sum_ctors" = Some AguaCheckerSourceFn0349.
Proof. reflexivity. Qed.
Lemma cons_block_recs_push_code :
  lookup AguaCheckerSourceProgram "cons_block_recs_push" = Some AguaCheckerSourceFn0347.
Proof. reflexivity. Qed.
Lemma cons_block_recs_tf_code :
  lookup AguaCheckerSourceProgram "cons_block_recs_tf" = Some AguaCheckerSourceFn0348.
Proof. reflexivity. Qed.
Lemma cons_block_ctors_code :
  lookup AguaCheckerSourceProgram "cons_block_ctors" = Some AguaCheckerSourceFn0345.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem one_rec fuel v a b c d e m values t :
  run AguaCheckerSourceProgram fuel "cons_block_recs_push" [v;a;b;c;d;e] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ cons_block_recs_push_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0347 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rules_to_erec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rules_to_erec" zzArgs zzHeap) as [[rules mrules]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec_info_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec_info_rec" zzArgs zzHeap) as [[info minfo]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_push" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_push" zzArgs zzHeap) as [[out mout]|err] eqn:Push;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  exact (proj2 (AguaLPendingEnvPush.push k v _ _ _ _ (from_run _ _ _ _ _ _ Push))).
Qed.

Theorem formers fuel shape raw forms n v i m values t :
  run AguaCheckerSourceProgram fuel "cons_block_inds" [shape;raw;forms;n;v;i] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + U n.
Proof.
  revert shape raw forms n v i m values t.
  induction fuel as [|k IH]; intros shape raw forms n v i m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ cons_block_inds_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0346 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). rewrite Zero. lia. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_caps_at" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_caps_at" zzArgs zzHeap) as [[cap mcap]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [headRow|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ind_info_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ind_info_rec" zzArgs zzHeap) as [[info minfo]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_push" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_push" zzArgs zzHeap) as [[out mout]|err] eqn:Push;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_inds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_inds" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (IH _ _ _ _ _ _ _ _ _ Tail), (proj2 (AguaLPendingEnvPush.push k v _ _ _ _ (from_run _ _ _ _ _ _ Push))),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Theorem constructors fuel params ptr n v m values t :
  run AguaCheckerSourceProgram fuel "cons_sum_ctors" [params;ptr;n;v] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + U n.
Proof.
  revert params ptr n v m values t.
  induction fuel as [|k IH]; intros params ptr n v m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ cons_sum_ctors_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0349 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). rewrite Zero. lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [desc|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [tags|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ctor_info_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ctor_info_rec" zzArgs zzHeap) as [[info minfo]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_push" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_push" zzArgs zzHeap) as [[out mout]|err] eqn:Push;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_sum_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_sum_ctors" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (IH _ _ _ _ _ _ _ Tail), (proj2 (AguaLPendingEnvPush.push k v _ _ _ _ (from_run _ _ _ _ _ _ Push))),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Theorem recursors fuel base shape i recs n v m values t :
  run AguaCheckerSourceProgram fuel "cons_block_recs_tf" [base;shape;i;recs;n;v] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + U n.
Proof.
  revert base shape i recs n v m values t.
  induction fuel as [|k IH]; intros base shape i recs n v m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ cons_block_recs_tf_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0348 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). rewrite Zero. lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [info|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recA|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recB|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recC|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_major_idx_at" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_major_idx_at" zzArgs zzHeap) as [[major mmajor]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_rule_prefix_at" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_rule_prefix_at" zzArgs zzHeap) as [[prefix mprefix]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "tgt_stored_rules" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "tgt_stored_rules" zzArgs zzHeap) as [[rules mrules]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_recs_push" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_recs_push" zzArgs zzHeap) as [[out mout]|err] eqn:Push;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_recs_tf" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_recs_tf" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (IH _ _ _ _ _ _ _ _ _ Tail), (one_rec _ _ _ _ _ _ _ _ _ _ Push),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Inductive Groups : nat -> word -> word -> word -> word -> mem ->
  list word -> mem -> Z -> Prop :=
| GroupsDone k params ptr n v m :
    X64Words.eqb n (W 0) = true ->
    Groups (Datatypes.S k) params ptr n v m [v] m 0
| GroupsMore k params ptr n v m row cells width pushed next rest final count :
    X64Words.eqb n (W 0) = false ->
    ld64 m (tier0 200) ptr = Ok row ->
    ld64 m (tier0 200) row = Ok cells ->
    ld64 m (tier0 200) (add row (W 1)) = Ok width ->
    run AguaCheckerSourceProgram k "cons_sum_ctors" [params;cells;width;v] m =
      Ok (pushed,next) ->
    run AguaCheckerSourceProgram k "cons_block_ctors"
      [params;add ptr (W 1);sub n (W 1);hd (W 0) pushed] next = Ok (rest,final) ->
    Groups k params (add ptr (W 1)) (sub n (W 1)) (hd (W 0) pushed) next rest final count ->
    Groups (Datatypes.S k) params ptr n v m [hd (W 0) rest] final (U width + count).

Theorem grouped fuel params ptr n v m values t :
  run AguaCheckerSourceProgram fuel "cons_block_ctors" [params;ptr;n;v] m = Ok (values,t) ->
  exists count, Groups fuel params ptr n v m values t count /\ U (hd (W 0) values) = U v + count.
Proof.
  revert params ptr n v m values t.
  induction fuel as [|k IH]; intros params ptr n v m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ cons_block_ctors_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & StateEq); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0345 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  {
    injection Body as Signal Final. subst sig last.
    apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
    subst t. rewrite Result. cbn [retVal hd tl].
    exists 0. split; [constructor; exact Empty|lia]. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err] eqn:Row;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [cells|err] eqn:Cells;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [width|err] eqn:Width;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_sum_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_sum_ctors" zzArgs zzHeap) as [[pushed next]|err] eqn:Head;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_ctors" zzArgs zzHeap) as [[rest final]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  destruct (IH _ _ _ _ _ _ _ Tail) as (count & Shape & Inc).
  exists (U width + count). split.
  - exact (GroupsMore k params ptr n v m row cells width pushed next rest final count
      Empty Row Cells Width Head Tail Shape).
  - rewrite Inc, (constructors _ _ _ _ _ _ _ _ Head). lia.
Qed.

End AguaLPendingBlockPush.
Print Assumptions AguaLPendingBlockPush.one_rec
  AguaLPendingBlockPush.formers
  AguaLPendingBlockPush.constructors
  AguaLPendingBlockPush.recursors
  AguaLPendingBlockPush.grouped.
