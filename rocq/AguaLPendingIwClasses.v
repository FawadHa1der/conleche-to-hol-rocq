(** The successful class guard obtains its record from the last rec4 in
    class_read_finish. Subsequent computations can move the frontier,
    but cannot move it below the returned record. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingIwMonotone
  AguaCheckerSourcePart005 AguaCheckerSourcePart009.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwMonotone.
Module AguaLPendingIwClasses.

Lemma finish_code :
  lookup AguaCheckerSourceProgram "class_read_finish" = Some AguaCheckerSourceFn0312.
Proof. reflexivity. Qed.
Lemma read_code :
  lookup AguaCheckerSourceProgram "class_read" = Some AguaCheckerSourceFn0310.
Proof. reflexivity. Qed.
Lemma classes_code :
  lookup AguaCheckerSourceProgram "check_block_classes" = Some AguaCheckerSourceFn0183.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Local Ltac rejected H r values :=
  injection H as Signal Last; subst r; rewrite values; cbn [retVal hd];
  rewrite X64Words.eqb_refl; discriminate.

Theorem finish k a b c d n m values t :
  run AguaCheckerSourceProgram k "class_read_finish" [a;b;c;d;n] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  U (add (hd (W 0) (tl values)) (W 3)) < top t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ finish_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0312 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read_mot_pos" ?args ?start] =>
      destruct (run p fuel "class_read_mot_pos" args start) as [[mot first]|err] eqn:Mot;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read_rec_cls" ?args ?start] =>
      destruct (run p fuel "class_read_rec_cls" args start) as [[recs second]|err] eqn:Recs;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) recs) (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "rec4" ?args ?start] =>
      destruct (run p fuel "rec4" args start) as [[data after]|err] eqn:Make;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal End. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  rewrite Result. cbn [retVal hd tl]. intro Accepted.
  destruct (AguaLPendingIwWrites.record_frame _ 4 k _ _ _ _
    AguaLPendingIwWrites.record4 ltac:(lia) ltac:(unfold wordModulus; lia) Make)
    as (_ & Base & Bump & Small).
  change (top after = top second + 4) in Bump.
  rewrite offset by lia. lia.
Qed.

Theorem read k a b c d n m values t :
  run AguaCheckerSourceProgram k "class_read" [a;b;c;d;n] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  U (add (hd (W 0) (tl values)) (W 3)) < top t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ read_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0310 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ptr|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ty|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "open_pis_at_fvars_f" ?args ?start] =>
      destruct (run p fuel "open_pis_at_fvars_f" args start) as [[opened first]|err] eqn:Opened;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) opened) (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [slot|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read_n_slots" ?args ?start] =>
      destruct (run p fuel "class_read_n_slots" args start) as [[count second]|err] eqn:Count;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read_slots" ?args ?start] =>
      destruct (run p fuel "class_read_slots" args start) as [[slots third]|err] eqn:Slots;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) slots) (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read_finish" ?args ?start] =>
      destruct (run p fuel "class_read_finish" args start) as [[recordData after]|err] eqn:Finish;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  rewrite Result. exact (finish _ _ _ _ _ _ _ _ _ Finish).
Qed.

Theorem classes k v shape a b c d m values t :
  run AguaCheckerSourceProgram k "check_block_classes" [v;shape;a;b;c;d] m = Ok (values,t) ->
  U (add (hd (W 0) values) (W 3)) < top t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ classes_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0183 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [np|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [recs|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nr|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read" ?args ?start] =>
      destruct (run p fuel "class_read" args start) as [[recordData first]|err] eqn:Read;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) recordData) (W 0)) eqn:Good;
    reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [start|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [n|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_read_classes" ?args ?start] =>
      destruct (run p fuel "class_read_classes" args start) as [[rows second]|err] eqn:Rows;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [params|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_block_classes_keys" ?args ?start] =>
      destruct (run p fuel "check_block_classes_keys" args start) as [[keys third]|err] eqn:Keys;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "class_majors" ?args ?start] =>
      destruct (run p fuel "class_majors" args start) as [[majors fourth]|err] eqn:Majors;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nf|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_block_classes_one_per_member" ?args ?start] =>
      destruct (run p fuel "check_block_classes_one_per_member" args start) as [[counts after]|err] eqn:Counts;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) counts) (W 0)); reduce_body Body; [discriminate|].
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  rewrite Result. cbn [retVal hd tl].
  pose proof (read _ _ _ _ _ _ _ _ _ Read Good).
  pose proof (monotone "class_read_classes" _ _ _ _ _ eq_refl Rows).
  pose proof (monotone "check_block_classes_keys" _ _ _ _ _ eq_refl Keys).
  pose proof (monotone "class_majors" _ _ _ _ _ eq_refl Majors).
  pose proof (monotone "check_block_classes_one_per_member" _ _ _ _ _ eq_refl Counts).
  lia.
Qed.

End AguaLPendingIwClasses.
Print Assumptions AguaLPendingIwClasses.finish AguaLPendingIwClasses.read
  AguaLPendingIwClasses.classes.
