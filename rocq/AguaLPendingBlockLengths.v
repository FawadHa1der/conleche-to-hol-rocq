(** Widths read by the generated formation, list and class routines.
    The two traversals for temporary recursor declarations and final rule
    installation can encounter different lengths, so no agreement is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart006 AguaCheckerSourcePart010 AguaCheckerSourcePart047 AguaLPendingBlockPush.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockLengths.

Lemma sl_cons_code :
  lookup AguaCheckerSourceProgram "sl_cons" = Some AguaCheckerSourceFn1509.
Proof. reflexivity. Qed.
Lemma check_block_teles_code :
  lookup AguaCheckerSourceProgram "check_block_teles" = Some AguaCheckerSourceFn0208.
Proof. reflexivity. Qed.
Lemma check_block_inds_cv_tas_go_code :
  lookup AguaCheckerSourceProgram "check_block_inds_cv_tas_go" = Some AguaCheckerSourceFn0195.
Proof. reflexivity. Qed.
Lemma check_block_inds_cv_tas_code :
  lookup AguaCheckerSourceProgram "check_block_inds_cv_tas" = Some AguaCheckerSourceFn0194.
Proof. reflexivity. Qed.
Lemma check_block_inds_code :
  lookup AguaCheckerSourceProgram "check_block_inds" = Some AguaCheckerSourceFn0193.
Proof. reflexivity. Qed.
Lemma class_rec_tys_ok_code :
  lookup AguaCheckerSourceProgram "class_rec_tys_ok" = Some AguaCheckerSourceFn0330.
Proof. reflexivity. Qed.
Lemma class_recs_rules_ok_go_code :
  lookup AguaCheckerSourceProgram "class_recs_rules_ok_go" = Some AguaCheckerSourceFn0332.
Proof. reflexivity. Qed.
Lemma class_recs_rules_ok_code :
  lookup AguaCheckerSourceProgram "class_recs_rules_ok" = Some AguaCheckerSourceFn0331.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem cons fuel x xs n m values t :
  run AguaCheckerSourceProgram fuel "sl_cons" [x;xs;n] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = U n + 1.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_cons_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1509 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_alloc" zzArgs zzHeap) as [[ptr mptr]|err];
        reduce_body Body; [|discriminate]
  end.
  do 1 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_copy" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_copy" zzArgs zzHeap) as [[out mout]|err];
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  exact (AguaLPendingEnvPush.no_wrap n Guard).
Qed.

Theorem telescopes fuel v param orig n m values t :
  run AguaCheckerSourceProgram fuel "check_block_teles" [v;param;orig;n] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = U n.
Proof.
  revert v param orig n m values t.
  induction fuel as [|k IH]; intros v param orig n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_teles_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0208 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). rewrite Zero. lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [w|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_tele" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_tele" zzArgs zzHeap) as [[tele mtele]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec2" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec2" zzArgs zzHeap) as [[recordData mrecordData]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_teles" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_teles" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (cons _ _ _ _ _ _ _ Cons), (IH _ _ _ _ _ _ _ Tail),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Theorem former_tail fuel p n m values t :
  run AguaCheckerSourceProgram fuel "check_block_inds_cv_tas_go" [p;n] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = U n.
Proof.
  revert p n m values t.
  induction fuel as [|k IH]; intros p n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_inds_cv_tas_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0195 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). rewrite Zero. lia. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_inds_cv_tas_go" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_inds_cv_tas_go" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [w1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [w2|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (cons _ _ _ _ _ _ _ Cons), (IH _ _ _ _ _ Tail),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Theorem types fuel v gen ntypes rs n cvs nc classes ncl m values t :
  run AguaCheckerSourceProgram fuel "class_rec_tys_ok" [v;gen;ntypes;rs;n;cvs;nc;classes;ncl] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = U n /\ U n <= U nc /\ U n <= U ncl.
Proof.
  revert v gen ntypes rs n cvs nc classes ncl m values t.
  induction fuel as [|k IH]; intros v gen ntypes rs n cvs nc classes ncl m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ class_rec_tys_ok_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0330 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.

  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
    pose proof (U_range nc). pose proof (U_range ncl). lia. }
  destruct (X64Words.eqb nc (W 0)) eqn:NoC; reduce_body Body; [discriminate|].
  destruct (X64Words.eqb ncl (W 0)) eqn:NoCl; reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [w0|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [w1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [w2|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_rec_ty_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_rec_ty_ok" zzArgs zzHeap) as [[headRow mheadRow]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_rec_tys_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_rec_tys_ok" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ Tail) as (Length & Enough1 & Enough2).
  rewrite (cons _ _ _ _ _ _ _ Cons).
  rewrite (AguaLPendingBasisWidth.pred n Empty) in Length, Enough1, Enough2.
  rewrite (AguaLPendingBasisWidth.pred nc NoC) in Enough1.
  rewrite (AguaLPendingBasisWidth.pred ncl NoCl) in Enough2. lia.
Qed.

Theorem former_list fuel x ts n m values t :
  run AguaCheckerSourceProgram fuel "check_block_inds_cv_tas" [x;ts;n] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = U n + 1.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_inds_cv_tas_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0194 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_inds_cv_tas_go" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_inds_cv_tas_go" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  rewrite (cons _ _ _ _ _ _ _ Cons), (former_tail _ _ _ _ _ _ Tail). reflexivity.
Qed.

Theorem install fuel v shape raw m values t :
  run AguaCheckerSourceProgram fuel "check_block_inds" [v;shape;raw] m = Ok (values,t) ->
  exists n, ld64 m (tier0 200) (add shape (W 1)) = Ok n /\
    U (hd (W 0) (tl (tl values))) = U n /\ U (hd (W 0) values) = U v + U n.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_inds_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0193 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [rows|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [n|err] eqn:Count;
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [headRow|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [np|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_tele" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_tele" zzArgs zzHeap) as [[tele mtele]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_teles" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_teles" zzArgs zzHeap) as [[teles mteles]|err] eqn:Teles;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_agree" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_agree" zzArgs zzHeap) as [[agree magree]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_with_sort" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_with_sort" zzArgs zzHeap) as [[sorted msorted]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_inds_cv_tas" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_inds_cv_tas" zzArgs zzHeap) as [[forms mforms]|err] eqn:Forms;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "cons_block_inds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "cons_block_inds" zzArgs zzHeap) as [[pushed mpushed]|err] eqn:Install;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  exists n. split; [exact Count|].
  rewrite (AguaLPendingBlockPush.formers _ _ _ _ _ _ _ _ _ _ Install),
    (former_list _ _ _ _ _ _ _ Forms), (telescopes _ _ _ _ _ _ _ _ Teles),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Theorem rules_go fuel v temp gen majors nm forms nf ptr n aux na m values t :
  run AguaCheckerSourceProgram fuel "class_recs_rules_ok_go" [v;temp;gen;majors;nm;forms;nf;ptr;n;aux;na] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = Z.min (U n) (U na).
Proof.
  revert v temp gen majors nm forms nf ptr n aux na m values t.
  induction fuel as [|k IH]; intros v temp gen majors nm forms nf ptr n aux na m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ class_recs_rules_ok_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0332 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Emptyn; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Emptyn. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
    pose proof (U_range na). rewrite Zero. lia. }
  destruct (X64Words.eqb na (W 0)) eqn:Emptyna; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    apply X64Words.eqb_spec in Emptyna. subst na.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
    pose proof (U_range n). rewrite Zero. lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ci|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [maj|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nfs|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (U maj <? U nfs); reduce_body Body.
  {
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [xs|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr0|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [off|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [len|err];
        reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_rules_ok" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_rules_ok" zzArgs zzHeap) as [[row mrow]|err];
          reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr1|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [size1|err];
        reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "target_major_at" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "target_major_at" zzArgs zzHeap) as [[major mmajor]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "rec4" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "rec4" zzArgs zzHeap) as [[data mdata]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_recs_rules_ok_go" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_recs_rules_ok_go" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    rewrite (cons _ _ _ _ _ _ _ Cons), (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail),
      (AguaLPendingBasisWidth.pred n Emptyn), (AguaLPendingBasisWidth.pred na Emptyna). lia.
  }
  {
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_rules_ok" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_rules_ok" zzArgs zzHeap) as [[row mrow]|err];
          reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr1|err];
        reduce_body Body; [|discriminate]
    end.
    match type of Body with
    | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [size1|err];
        reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "target_major_at" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "target_major_at" zzArgs zzHeap) as [[major mmajor]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "rec4" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "rec4" zzArgs zzHeap) as [[data mdata]|err];
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "class_recs_rules_ok_go" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "class_recs_rules_ok_go" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    rewrite (cons _ _ _ _ _ _ _ Cons), (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail),
      (AguaLPendingBasisWidth.pred n Emptyn), (AguaLPendingBasisWidth.pred na Emptyna). lia.
  }
Qed.

Theorem rules fuel v temp gen majors nm forms nf m values t :
  run AguaCheckerSourceProgram fuel "class_recs_rules_ok" [v;temp;gen;majors;nm;forms;nf] m = Ok (values,t) ->
  U (hd (W 0) (tl values)) = Z.min (U nf) (U nm).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_recs_rules_ok_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0331 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_recs_rules_ok_go" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_recs_rules_ok_go" zzArgs zzHeap) as [[out mout]|err] eqn:Rules;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  exact (rules_go _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rules).
Qed.

End AguaLPendingBlockLengths.
Print Assumptions AguaLPendingBlockLengths.cons
  AguaLPendingBlockLengths.telescopes
  AguaLPendingBlockLengths.former_tail
  AguaLPendingBlockLengths.types
  AguaLPendingBlockLengths.former_list
  AguaLPendingBlockLengths.install
  AguaLPendingBlockLengths.rules_go
  AguaLPendingBlockLengths.rules.
