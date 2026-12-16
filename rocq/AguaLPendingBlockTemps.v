(** Temporary environment views. The undo list has exactly the
    number of temporary pushes. The real pop loop consumes one entry
    and one view word on every iteration. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart007 AguaCheckerSourcePart008 AguaCheckerSourcePart014 AguaCheckerSourcePart019 AguaLPendingBlockLengths.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockTemps.

Lemma class_fe_r_go_code :
  lookup AguaCheckerSourceProgram "class_fe_r_go" = Some AguaCheckerSourceFn0256.
Proof. reflexivity. Qed.
Lemma class_fe_r_code :
  lookup AguaCheckerSourceProgram "class_fe_r" = Some AguaCheckerSourceFn0255.
Proof. reflexivity. Qed.
Lemma env_pop_temp_code :
  lookup AguaCheckerSourceProgram "env_pop_temp" = Some AguaCheckerSourceFn0454.
Proof. reflexivity. Qed.
Lemma gen_rec_check_pop_all_code :
  lookup AguaCheckerSourceProgram "gen_rec_check_pop_all" = Some AguaCheckerSourceFn0608.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem temporary_go fuel cvs n major recs nr v i m values t :
  run AguaCheckerSourceProgram fuel "class_fe_r_go" [cvs;n;major;recs;nr;v;i] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + U (hd (W 0) (tl (tl values))).
Proof.
  revert cvs n major recs nr v i m values t.
  induction fuel as [|k IH]; intros cvs n major recs nr v i m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ class_fe_r_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0256 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). lia. }
  destruct (X64Words.eqb major (W 0)); reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [first|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_row_get" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_row_get" zzArgs zzHeap) as [[row mrow]|err];
        reduce_body Body; [|discriminate]
  end.
  destruct (U i <? U nr); reduce_body Body.
  {
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recordPtr|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [field2|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [field1|err];
        reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_fe_r_rec" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_fe_r_rec" zzArgs zzHeap) as [[info minfo]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "env_push" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "env_push" zzArgs zzHeap) as [[pushed mpushed]|err] eqn:Push;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "rec3" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "rec3" zzArgs zzHeap) as [[undo mundo]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_fe_r_go" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_fe_r_go" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[undos mundos]|err] eqn:Cons;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    rewrite (IH _ _ _ _ _ _ _ _ _ _ Tail),
      (proj2 (AguaLPendingEnvPush.push k v _ _ _ _ (from_run _ _ _ _ _ _ Push))),
      (AguaLPendingBlockLengths.cons _ _ _ _ _ _ _ Cons). lia.
  }
  {
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_fe_r_rec" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_fe_r_rec" zzArgs zzHeap) as [[info minfo]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "env_push" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "env_push" zzArgs zzHeap) as [[pushed mpushed]|err] eqn:Push;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "rec3" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "rec3" zzArgs zzHeap) as [[undo mundo]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_fe_r_go" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_fe_r_go" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[undos mundos]|err] eqn:Cons;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    rewrite (IH _ _ _ _ _ _ _ _ _ _ Tail),
      (proj2 (AguaLPendingEnvPush.push k v _ _ _ _ (from_run _ _ _ _ _ _ Push))),
      (AguaLPendingBlockLengths.cons _ _ _ _ _ _ _ Cons). lia.
  }
Qed.

Theorem temporary fuel shape cvs n classes major v m values t :
  run AguaCheckerSourceProgram fuel "class_fe_r" [shape;cvs;n;classes;major;v] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + U (hd (W 0) (tl (tl values))).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_fe_r_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0255 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recs|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nr|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_fe_r_go" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_fe_r_go" zzArgs zzHeap) as [[out mout]|err] eqn:Go;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  exact (temporary_go _ _ _ _ _ _ _ _ _ _ _ Go).
Qed.

Theorem pop fuel v a b c m values t :
  run AguaCheckerSourceProgram fuel "env_pop_temp" [v;a;b;c] m = Ok (values,t) ->
  0 < U v -> U (hd (W 0) values) = U v - 1.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ env_pop_temp_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0454 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "env_row_set" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_row_set" zzArgs zzHeap) as [[row mrow]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [counter|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb counter (W 0)); reduce_body Body.
  {
    intro Positive. destruct (X64Words.eqb v (W 0)) eqn:Nonzero; reduce_body Body.
    { apply X64Words.eqb_spec in Nonzero. subst v. rewrite U_W in Positive.
      change (0 < 0) in Positive. lia. }
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    exact (AguaLPendingBasisWidth.pred v Nonzero).
  }
  {
    do 1 match type of Body with
    | context [if bound ?addr ?xs then _ else _] =>
        destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
    end.
    intro Positive. destruct (X64Words.eqb v (W 0)) eqn:Nonzero; reduce_body Body.
    { apply X64Words.eqb_spec in Nonzero. subst v. rewrite U_W in Positive.
      change (0 < 0) in Positive. lia. }
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    exact (AguaLPendingBasisWidth.pred v Nonzero).
  }
Qed.

Definition undo :=
  While (Compare AguaL.Ult (Const (W 0)) (Var 3))
    (Seq (Assign 3 (Binary BSub (Var 3) (Const (W 1))))
      (Seq (Assign 4 (Ld64 200 (Binary BAdd (Var 1) (Var 3))))
        (Call [0%nat] "env_pop_temp" [Var 0;(Ld64 200 (Var 4));
         (Ld64 200 (Binary BAdd (Var 4) (Const (W 1))));
         (Ld64 200 (Binary BAdd (Var 4) (Const (W 2))))]))).
Definition popBody :=
  Seq (Assign 3 (Var 2)) (Seq undo (Return [Var 0])).
Lemma pop_body : body AguaCheckerSourceFn0608 = popBody.
Proof. reflexivity. Qed.

Lemma loop k s sig t :
  U (locals s 3%nat) <= U (locals s 0%nat) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) undo s = Ok (sig,t) ->
  sig = Normal /\ U (locals t 0%nat) = U (locals s 0%nat) - U (locals s 3%nat).
Proof.
  assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
  revert s. induction k as [|k IH]; intros s Enough Body.
  all: unfold undo in Body; reduce_body Body.
  all: destruct (U (W 0) <? U (locals s 3%nat)) eqn:Inside; reduce_body Body.
  2,4: injection Body as Signal Final; subst sig t; apply Z.ltb_ge in Inside;
    pose proof (U_range (locals s 3%nat)); split; [reflexivity|lia].
  all: match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recordPtr|err];
      reduce_body Body; [|discriminate]
  end.
  all: match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [a|err];
      reduce_body Body; [|discriminate]
  end.
  all: match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [b|err];
      reduce_body Body; [|discriminate]
  end.
  all: match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [c|err];
      reduce_body Body; [|discriminate]
  end.
  all: rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  all: match type of Body with
  | context [run ?zzProg ?zzFuel "env_pop_temp" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "env_pop_temp" zzArgs zzHeap) as [[vs next]|err] eqn:Pop;
        reduce_body Body; [|discriminate]
  end.
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. apply Z.ltb_lt in Inside.
    assert (Pos : 0 < U (locals s 0%nat)) by lia.
    pose proof (pop _ _ _ _ _ _ _ _ Pop Pos) as Decrease.
    assert (NE : X64Words.eqb (locals s 3%nat) (W 0) = false).
    { apply X64Words.eqb_false. intro Equal. rewrite Equal in Inside. lia. }
    pose proof (AguaLPendingBasisWidth.pred _ NE) as Dec.
    match type of Body with
    | step _ _ _ ?after = _ => specialize (IH after)
    end.
    cbn [locals setLoc setLocs Nat.eqb hd tl heap] in IH.
    assert (Next : U (sub (locals s 3%nat) (W 1)) <= U (hd (W 0) vs)) by lia.
    destruct (IH Next Body) as [NormalEnd Count].
    cbn [locals setLoc setLocs Nat.eqb hd tl heap] in Count.
    split; [exact NormalEnd|lia].
Qed.

Local Opaque undo.

Theorem restore fuel v ptr n m values t :
  run AguaCheckerSourceProgram fuel "gen_rec_check_pop_all" [v;ptr;n] m = Ok (values,t) ->
  U n <= U v -> U (hd (W 0) values) = U v - U n.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ gen_rec_check_pop_all_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. rewrite pop_body in Body. unfold popBody in Body. reduce_body Body.
  intro Enough.
  match type of Body with
  | context [step ?p ?e undo ?start] =>
      destruct (step p e undo start) as [[r middle]|err] eqn:Walk;
        cbn [bind] in Body; [|discriminate]
  end.
  destruct (loop k (setLoc (State m (localsInit [v;ptr;n])) 3 n) r middle Enough Walk)
    as [SignalEnd Count]. subst r. reduce_body Body.
  injection Body as Signal Final. subst sig. rewrite Result. exact Count.
Qed.

End AguaLPendingBlockTemps.
Print Assumptions AguaLPendingBlockTemps.temporary_go
  AguaLPendingBlockTemps.temporary
  AguaLPendingBlockTemps.pop
  AguaLPendingBlockTemps.loop
  AguaLPendingBlockTemps.restore.
