(** The block pass header forwards the actual visibility, and
    the six-word split carries the three original lengths. The allocator
    reserves the entire range, including its non-wrapping right end. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart006 AguaCheckerSourcePart027 AguaCheckerSourcePart043 AguaCheckerSourcePart047 AguaLArenaMemory AguaLIwAlloc AguaLIwAllocFrame AguaLArenaWriteRecordValue AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockRecord.

Lemma iw_alloc_code :
  lookup AguaCheckerSourceProgram "iw_alloc" = Some AguaCheckerSourceFn0865.
Proof. reflexivity. Qed.
Lemma check_block_pass_rec_code :
  lookup AguaCheckerSourceProgram "check_block_pass_rec" = Some AguaCheckerSourceFn0197.
Proof. reflexivity. Qed.
Lemma rec6_code :
  lookup AguaCheckerSourceProgram "rec6" = Some AguaCheckerSourceFn1392.
Proof. reflexivity. Qed.
Lemma iw_copy_code :
  lookup AguaCheckerSourceProgram "iw_copy" = Some AguaCheckerSourceFn0866.
Proof. reflexivity. Qed.
Lemma sl_cons_code :
  lookup AguaCheckerSourceProgram "sl_cons" = Some AguaCheckerSourceFn1509.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Import AguaLArenaMemory AguaLIwAlloc AguaLIwAllocFrame AguaLArenaWriteRecordValue AguaLFrontIdGet.
Definition top m := U (readWord m (tier0 1) (W 200)).
Definition cell m p := readWord m (tier0 200) p.

Lemma alloc fuel n m vals t :
  run AguaCheckerSourceProgram fuel "iw_alloc" [n] m = Ok (vals,t) ->
  U (hd (W 0) vals) = top m /\ top m + U n < wordModulus /\
  top t = top m + U n /\ (forall q, cell t q = cell m q).
Proof.
  intro Call.
  assert (Exact : lookup AguaCheckerSourceProgram "iw_alloc" = Some exactIwAlloc)
    by exact iw_alloc_code.
  destruct (iw_alloc_execution AguaCheckerSourceProgram fuel "iw_alloc"
    (State m (localsInit [])) n vals (State t (localsInit []))
    Exact (from_run _ _ _ _ _ _ Call)) as
    (base & Values & Base & Final & Room & Safe & Header).
  cbn [heap locals] in Base, Final, Safe, Header. subst vals.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  unfold top. rewrite <- Base, (iw_alloc_new_frontier _ _ _ Header Safe).
  split; [reflexivity|]. split; [exact Safe|]. split; [reflexivity|].
  intro q. unfold cell, iwAllocMemory. apply read_word_set64_other. discriminate.
Qed.

Lemma offset ptr i :
  0 <= i -> U ptr + i < wordModulus -> U (add ptr (W i)) = U ptr + i.
Proof.
  intros Pos Small. pose proof (U_range ptr).
  rewrite add_unsigned, U_W, (Z.mod_small i wordModulus) by lia.
  apply Z.mod_small. lia.
Qed.
Lemma distinct ptr i :
  1 <= i -> U ptr + i < wordModulus -> add ptr (W i) <> ptr.
Proof. intros Pos Small Equal. apply (f_equal U) in Equal. rewrite offset in Equal by lia. lia. Qed.
Lemma separate ptr i j :
  0 <= i < j -> U ptr + j < wordModulus -> add ptr (W j) <> add ptr (W i).
Proof. intros Pos Small Equal. apply (f_equal U) in Equal. rewrite !offset in Equal by lia. lia. Qed.
Lemma write_top m p v : top (set64 m (tier0 200) p v) = top m.
Proof. unfold top. rewrite read_word_set64_other by discriminate. reflexivity. Qed.

(** Keep the fields after index zero abstract while traversing the
    caller. The induction below checks a single store and its effect on
    the visibility word. The concrete instruction list is pinned by
    pass_body. *)
Local Fixpoint pass_fields (slots : list nat) : stmt :=
  match slots with
  | [] => Return [Var 19]
  | i :: rest =>
      Seq (St64 200 (Binary BAdd (Var 19) (Const (W (Z.of_nat i)))) (Var i))
        (pass_fields rest)
  end.
Local Definition pass_stores :=
  Seq (St64 200 (Var 19) (Var 0))
    (pass_fields [1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat;9%nat;
      10%nat;11%nat;12%nat;13%nat;14%nat;15%nat;16%nat;17%nat;18%nat]).

Local Lemma pass_body :
  body AguaCheckerSourceFn0197 =
    Seq (Call [19%nat] "iw_alloc" [Const (W 19)]) pass_stores.
Proof. reflexivity. Qed.

Local Lemma keep_pass_fields p k slots s sig last :
  Forall (fun i => (1 <= i <= 18)%nat) slots ->
  U (locals s 19%nat) + 19 < wordModulus ->
  step p k (pass_fields slots) s = Ok (sig,last) ->
  sig = Returned [locals s 19%nat] /\
  cell (heap last) (locals s 19%nat) = cell (heap s) (locals s 19%nat).
Proof.
  revert s. induction slots as [|i rest IH]; intros s Fields Safe Body.
  - cbn [pass_fields step evalArgs evalE bind] in Body.
    injection Body as Signal EndState. subst sig last. split; reflexivity.
  - inversion Fields as [|j js Index Tail]; subst.
    cbn [pass_fields step evalE evalBin bind] in Body.
    destruct (bound (add (locals s 19%nat) (W (Z.of_nat i))) (words (heap s) (tier0 200)));
      cbn [bind] in Body; [|discriminate].
    destruct (IH (setHeap s (set64 (heap s) (tier0 200)
      (add (locals s 19%nat) (W (Z.of_nat i))) (locals s i))) Tail Safe Body)
      as [Signal Value].
    cbn [locals heap setHeap] in Signal, Value.
    split; [exact Signal|]. rewrite Value. unfold cell.
    apply read_word_set64_index. apply distinct; lia.
Qed.

Local Opaque pass_fields.
Local Lemma pass_first p k s sig last :
  U (locals s 19%nat) + 19 < wordModulus ->
  step p k pass_stores s = Ok (sig,last) ->
  sig = Returned [locals s 19%nat] /\
  cell (heap last) (locals s 19%nat) = locals s 0%nat.
Proof.
  intros Safe Body. cbn [pass_stores step evalE bind] in Body.
  destruct (bound (locals s 19%nat) (words (heap s) (tier0 200))) eqn:Room;
    cbn [bind] in Body; [|discriminate].
  match type of Body with
  | step _ _ (pass_fields ?slots) ?mid = _ =>
    assert (Fields : Forall (fun i => (1 <= i <= 18)%nat) slots)
      by (repeat constructor; lia);
    destruct (keep_pass_fields p k slots mid sig last Fields Safe Body)
      as [Signal Value]
  end.
  cbn [locals heap setHeap] in Signal, Value.
  split; [exact Signal|]. rewrite Value. unfold cell. apply read_word_here. exact Room.
Qed.

Local Opaque pass_stores.
Theorem pass_record fuel v x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 m values t :
  run AguaCheckerSourceProgram fuel "check_block_pass_rec" [v;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11;x12;x13;x14;x15;x16;x17;x18] m = Ok (values,t) ->
  cell t (hd (W 0) values) = v.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_pass_rec_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. rewrite pass_body in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_alloc" zzArgs zzHeap) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  destruct (alloc _ _ _ _ _ Alloc) as [Base [Small _]].
  assert (Nineteen : U (W 19) = 19) by (rewrite U_W; reflexivity).
  rewrite Nineteen in Small.
  assert (Safe : U (hd (W 0) ptr) + 19 < wordModulus) by lia.
  match type of Body with
  | step ?p ?e pass_stores ?mid = _ =>
      destruct (pass_first p e mid sig last Safe Body) as [Signal Value]
  end.
  cbn [locals setLoc localsInit nth Nat.eqb] in Signal, Value.
  apply (f_equal heap) in StateEq. cbn [heap] in StateEq.
  subst sig t. rewrite Result. exact Value.
Qed.

Theorem split_record fuel a na b nb c nc m values t :
  run AguaCheckerSourceProgram fuel "rec6" [a;na;b;nb;c;nc] m = Ok (values,t) ->
  let p := hd (W 0) values in
  U p + 6 <= top t /\ U p + 6 < wordModulus /\
  cell t (add p (W 1)) = na /\ cell t (add p (W 3)) = nb /\
  cell t (add p (W 5)) = nc.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rec6_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1392 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_alloc" zzArgs zzHeap) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  do 6 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  destruct (alloc _ _ _ _ _ Alloc) as [Base [Small [Next _]]].
  assert (Six : U (W 6) = 6) by (rewrite U_W; reflexivity).
  rewrite Six in Small, Next.
  repeat rewrite write_top. split; [lia|]. split; [lia|]. unfold cell.
  split.
  - repeat rewrite read_word_set64_index by (apply separate; lia).
    apply read_word_here. assumption.
  - split.
    + repeat rewrite read_word_set64_index by (apply separate; lia).
      apply read_word_here. assumption.
    + apply read_word_here. assumption.
Qed.

Theorem copy fuel dest src n m values t :
  run AguaCheckerSourceProgram fuel "iw_copy" [dest;src;n] m = Ok (values,t) ->
  U dest + U n < wordModulus -> forall q, U q < U dest -> cell t q = cell m q.
Proof.
  revert dest src n m values t.
  induction fuel as [|k IH]; intros dest src n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ iw_copy_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & StateEq); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0866 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig last.
    apply (f_equal heap) in StateEq. cbn [heap] in StateEq. subst t. intros Safe q Before. reflexivity. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [value|err];
      reduce_body Body; [|discriminate]
  end.
  do 1 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_copy" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_copy" zzArgs zzHeap) as [[out mout]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq. subst t.
  intros Safe q Before.
  pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
  pose proof (U_range (sub n (W 1))) as Range.
  assert (Next : U (add dest (W 1)) = U dest + 1) by (apply offset; lia).
  rewrite (IH _ _ _ _ _ _ Tail) by lia.
  unfold cell. apply read_word_set64_index. intro Equal. subst q. lia.
Qed.

Theorem extend fuel x xs n m values t :
  run AguaCheckerSourceProgram fuel "sl_cons" [x;xs;n] m = Ok (values,t) ->
  forall q, U q < top m -> cell t q = cell m q.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_cons_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & StateEq).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1509 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Safe; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_alloc" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_alloc" zzArgs zzHeap) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  do 1 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "iw_copy" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "iw_copy" zzArgs zzHeap) as [[out mout]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq. subst t.
  intros q Before. destruct (alloc _ _ _ _ _ Alloc) as [Base [Small [_ Keep]]].
  rewrite (AguaLPendingEnvPush.no_wrap _ Safe) in Small.
  pose proof (U_range n).
  assert (Next : U (add (hd (W 0) ptr) (W 1)) = top m + 1).
  { rewrite offset by lia. lia. }
  rewrite (copy _ _ _ _ _ _ _ Copy) by lia. rewrite <- (Keep q). unfold cell.
  apply read_word_set64_index. intro Equal. rewrite Equal in Base. lia.
Qed.

End AguaLPendingBlockRecord.
Print Assumptions AguaLPendingBlockRecord.alloc
  AguaLPendingBlockRecord.offset
  AguaLPendingBlockRecord.pass_record
  AguaLPendingBlockRecord.split_record
  AguaLPendingBlockRecord.copy
  AguaLPendingBlockRecord.extend.
