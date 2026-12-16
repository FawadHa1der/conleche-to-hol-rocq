(** The pass record is built after the classes record. Recover the
    classes pointer from the literal store at offset 14, including
    preservation through stores 15 to 18. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingIwMonotone AguaLPendingIwClasses
  AguaLPendingBlockSites AguaLArenaWriteRecordValue AguaCheckerSourcePart006.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingIwMonotone
  AguaLPendingBlockSites AguaLArenaWriteRecordValue.
Module AguaLPendingIwPass.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma field p k width target slots s sig last :
  (target < width)%nat ->
  Forall (fun i => (i < width)%nat) slots ->
  U (locals s width) + Z.of_nat width < wordModulus ->
  step p k (fields width slots) s = Ok (sig,last) ->
  cell (heap last) (add (locals s width) (W (Z.of_nat target))) =
  if existsb (Nat.eqb target) slots then locals s target
  else cell (heap s) (add (locals s width) (W (Z.of_nat target))).
Proof.
  intro Target. revert s. induction slots as [|i tail IH]; intros s Bound Safe Run.
  - cbn [fields step evalArgs evalE bind] in Run.
    injection Run as Signal Last. subst last. reflexivity.
  - inversion Bound as [|j js Index Rest]. subst.
    cbn [fields step evalE evalBin bind] in Run.
    destruct (bound (add (locals s width) (W (Z.of_nat i))) (words (heap s) (tier0 200)))
      eqn:Room; cbn [bind] in Run; [|discriminate].
    pose proof (IH (setHeap s (set64 (heap s) (tier0 200)
      (add (locals s width) (W (Z.of_nat i))) (locals s i))) Rest Safe Run) as After.
    cbn [heap locals setHeap] in After.
    rewrite After. cbn [existsb].
    destruct (existsb (Nat.eqb target) tail).
    + rewrite orb_true_r. reflexivity.
    + rewrite orb_false_r. destruct (Nat.eqb target i) eqn:Eq.
      * apply Nat.eqb_eq in Eq. subst i. unfold cell. apply read_word_here. exact Room.
      * apply Nat.eqb_neq in Eq. unfold cell. apply read_word_set64_index.
        intro Equal. apply (f_equal U) in Equal. rewrite !offset in Equal by lia. lia.
Qed.

Local Opaque fields.
Lemma forwarded_record fname width fuel args m ws t target :
  lookup AguaCheckerSourceProgram fname = Some (recordDecl width (seq 1 (width-1))) ->
  Z.of_nat width < wordModulus ->
  run AguaCheckerSourceProgram fuel fname args m = Ok (ws,t) ->
  (1 <= target < width)%nat ->
  cell t (add (hd (W 0) ws) (W (Z.of_nat target))) = localsInit args target.
Proof.
  intros Lookup Small Run Target.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [recordDecl body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [W (Z.of_nat width)] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (allocated _ _ _ _ _ Alloc) as (_ & Base & Safe & _).
  rewrite U_W,Z.mod_small in Safe by lia.
  assert (Room : U (hd (W 0) ptr) + Z.of_nat width < wordModulus) by lia.
  rewrite Nat.eqb_refl in Body. reduce_body Body.
  destruct (bound (hd (W 0) ptr) (words next (tier0 200)));
    reduce_body Body; [|discriminate].
  assert (Indices : Forall (fun i => (i < width)%nat) (seq 1 (width-1))).
  { apply Forall_forall. intros i H. apply in_seq in H. lia. }
  assert (Selected : existsb (Nat.eqb target) (seq 1 (width-1)) = true).
  { apply existsb_exists. exists target. split; [apply in_seq; lia|apply Nat.eqb_refl]. }
  match type of Body with
  | step ?p ?e (fields _ _) ?mid = _ =>
      assert (At : locals mid width = hd (W 0) ptr) by
        (cbn [locals setHeap setLoc]; try rewrite Nat.eqb_refl; reflexivity);
      destruct (record_fields p e width _ mid sig last Indices
        ltac:(rewrite At; exact Room) Body) as [Signal _];
      pose proof (field p e width target _ mid sig last (proj2 Target) Indices
        ltac:(rewrite At; exact Room) Body) as Value;
      rewrite At in Signal,Value
  end.
  rewrite Selected in Value. cbn [locals setLoc setHeap] in Value.
  assert (Other : Nat.eqb target width = false) by (apply Nat.eqb_neq; lia).
  rewrite Other in Value. apply (f_equal heap) in Final. cbn [heap] in Final.
  subst sig t. rewrite Result. exact Value.
Qed.

Lemma forwarded fuel args m ws t target :
  run AguaCheckerSourceProgram fuel "check_block_pass_rec" args m = Ok (ws,t) ->
  (1 <= target < 19)%nat ->
  cell t (add (hd (W 0) ws) (W (Z.of_nat target))) = localsInit args target.
Proof.
  exact (forwarded_record _ 19 fuel args m ws t target record19
    ltac:(unfold wordModulus; lia)).
Qed.

Definition Stored m pass :=
  U (add pass (W 14)) < top m /\
  U (add (cell m (add pass (W 14))) (W 3)) < top m.

Lemma carry m t p : Stored m p -> Grows m t -> Stored t p.
Proof.
  intros [First Second] [Bound Kept].
  unfold Stored. rewrite Kept by exact First. split; lia.
Qed.

Theorem pass fuel v shape raw m values t :
  run AguaCheckerSourceProgram fuel "check_block_pass" [v;shape;raw] m = Ok (values,t) ->
  Stored t (hd (W 0) values).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_pass_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0196 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_inds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_inds" zzArgs zzHeap) as [[inductives minductives]|err] eqn:Ind;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "flush_caches" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "flush_caches" zzArgs zzHeap) as [[flush mflush]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [members|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nm|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_ctors" zzArgs zzHeap) as [[ctors mctors]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_nest_ctx" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_nest_ctx" zzArgs zzHeap) as [[ctx mctx]|err];
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [own|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nown|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_classes" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_classes" zzArgs zzHeap) as [[classes mclasses]|err] eqn:Callclasses;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_positivity" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_positivity" zzArgs zzHeap) as [[positive mpositive]|err] eqn:Callpositive;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "class_seeds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "class_seeds" zzArgs zzHeap) as [[seeds mseeds]|err] eqn:Callseeds;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "nest_seeds" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "nest_seeds" zzArgs zzHeap) as [[nest mnest]|err] eqn:Callnest;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [off1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [len1|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [off2|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [len2|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "check_block_pass_rec" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "check_block_pass_rec" zzArgs zzHeap) as [[out mout]|err] eqn:RecordCall;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  pose proof (AguaLPendingIwClasses.classes _ _ _ _ _ _ _ _ _ _ Callclasses) as Built.
  pose proof (monotone "check_block_positivity" _ _ _ _ _ eq_refl Callpositive).
  pose proof (monotone "class_seeds" _ _ _ _ _ eq_refl Callseeds).
  pose proof (monotone "nest_seeds" _ _ _ _ _ eq_refl Callnest).
  destruct (record_frame _ 19 _ _ _ _ _ record19 ltac:(lia) ltac:(unfold wordModulus; lia)
    RecordCall) as (_ & Base & End & Safe).
  change (top mout = top mnest + 19) in End.
  pose proof (forwarded _ _ _ _ _ 14 RecordCall ltac:(lia)) as Read.
  change (cell mout (add (hd (W 0) out) (W 14)) = hd (W 0) classes) in Read.
  unfold Stored. rewrite Read. split; [rewrite offset by lia|]; lia.
Qed.

End AguaLPendingIwPass.
