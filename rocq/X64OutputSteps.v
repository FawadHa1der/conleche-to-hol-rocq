(** Reusable rules for a relocated sequence of current-memory bytes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM X64DecodeChecker
  X64CallHoare X64MainMoves X64PrintGuard X64OutputExecution AguaLGenLea.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM X64DecodeChecker
  X64CallHoare X64MainMoves X64PrintGuard X64OutputExecution AguaLGenLea.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputSteps.

Definition site b a := W (a + b).
Definition Step b a d bits target next rest :=
  choose (outputExecute (State d (site b a))) bits =
    Some (State next (site b target),rest).

Lemma advance b a n k : a + Z.of_nat n = k -> offset (site b a) n = site b k.
Proof.
  intro Add. unfold offset, site. rewrite U_W, W_add_mod. apply (f_equal W). lia.
Qed.

Lemma relocate b a delta target :
  a + delta = target -> add (site b a) (W delta) = site b target.
Proof. intro Sum. unfold site. rewrite W_add_W. apply (f_equal W). lia. Qed.

Lemma extra_step b a k d bits xs op n next rest :
  (List.length xs <= 15)%nat ->
  a + Z.of_nat n = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) = None) ->
  (forall suffix, decodeExtra (xs ++ suffix) = Some (op,n)) ->
  choose (runExtra d (site b k) op) bits = Some (State next (site b k),rest) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k next rest.
Proof.
  intros Length Sum Old New Run Code.
  destruct (current_prefix 15 _ _ _ Code Length) as [suffix Window].
  unfold Step, outputExecute. cbn [machine pc].
  rewrite Window, Old, New, (advance _ _ _ _ Sum). exact Run.
Qed.

Lemma lea_step b a k d bits xs r delta target :
  (List.length xs <= 15)%nat -> a + 7 = k -> k + delta = target ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) = None) ->
  (forall suffix, decodeExtra (xs ++ suffix) = Some (LeaRip r delta,7%nat)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k (setReg d r (site b target)) bits.
Proof.
  intros Width Sum Delta Old New.
  refine (extra_step b a k d bits xs (LeaRip r delta) 7 _ _ Width Sum Old New _).
  cbn [runExtra]. rewrite (relocate _ _ _ _ Delta). reflexivity.
Qed.

Lemma regular_step b a k d bits xs op n next rest :
  (List.length xs <= 15)%nat -> a + Z.of_nat n = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) = Some (op,n)) ->
  (forall j : string -> word,
    choose (interp j (site b k) op d (fun t => Done (State t (site b k)))
      (fun q t => Done (State t q))) bits = Some (State next (site b k),rest)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k next rest.
Proof.
  intros Width Sum Decode Run Code.
  destruct (current_prefix 15 _ _ _ Code Width) as [suffix Window].
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc].
  rewrite Window, Decode, (advance _ _ _ _ Sum).
  exact (Run (fun _ => numericTarget (site b a) (xs ++ suffix))).
Qed.

Lemma direct_call b a k target delta d bits disp :
  (List.length disp = 4)%nat -> a + 5 = k -> k + delta = target ->
  signedLE 4 disp = Some delta ->
  (exists v, load 8 (dmem d) (callSP d) = Some v) ->
  BytesAt (dmem d) (site b a) (B 232 :: disp) ->
  Step b a d bits target (callState d (site b k)) bits.
Proof.
  intros Width Sum Delta Read [v Owned] Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [List.length]; lia)) as [suffix Window].
  pose proof (proj2 (signedLE_prefix _ _ suffix _ Read)) as Signed.
  pose proof (advance b a 5 k Sum) as Next.
  assert (Target : numericTarget (site b a) ((B 232 :: disp) ++ suffix) = site b target).
  { change (displacementTarget (site b a) 5 4 (disp ++ suffix) = site b target).
    unfold displacementTarget. rewrite Signed, Next. exact (relocate _ _ _ _ Delta). }
  assert (Decode : numericDecode (site b a) ((B 232 :: disp) ++ suffix) =
    Some (Call EmptyString,5%nat)).
  { change (relative (fun _ => numericTarget (site b a) ((B 232 :: disp) ++ suffix))
      EmptyString (site b a) Call 5 4 (disp ++ suffix) = Some (Call EmptyString,5%nat)).
    unfold relative. rewrite Signed, Target, Next, (relocate _ _ _ _ Delta), X64Words.eqb_refl.
    reflexivity. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc].
  rewrite Window, Decode, Target, Next.
  change (choose (writeMem 8 (setReg d RSP (callSP d)) (callSP d) (site b k)
    (fun d' => Done (State d' (site b target)))) bits =
    Some (State (callState d (site b k)) (site b target),bits)).
  unfold writeMem. cbn [setReg dmem]. rewrite Owned. reflexivity.
Qed.

Lemma conditional b a k target delta d bits xs c :
  (List.length xs <= 15)%nat -> a + 2 = k -> k + delta = target ->
  (forall suffix, numericTarget (site b a) (xs ++ suffix) = add (offset (site b a) 2) (W delta)) ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) = Some (JumpIf c EmptyString,2%nat)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits (if test c (status d) then target else k) d bits.
Proof.
  intros Width Sum Delta Target Decode Code.
  destruct (current_prefix 15 _ _ _ Code Width) as [suffix Window].
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc].
  rewrite Window, Decode, Target, (advance b a 2 k Sum), (relocate _ _ _ _ Delta).
  cbn [interp]. destruct (test c (status d)); reflexivity.
Qed.

Lemma link b a k d bits next rest count final last :
  Step b a d bits k next rest ->
  drive outputExecute count (State next (site b k)) rest = Some (final,last) ->
  drive outputExecute (Datatypes.S count) (State d (site b a)) bits = Some (final,last).
Proof. unfold Step. intros One More. cbn [drive]. rewrite One. exact More. Qed.

Lemma subbytes m b a xs i row :
  firstn (List.length row) (skipn i xs) = row ->
  BytesAt m (site b a) xs ->
  BytesAt m (site b (a + Z.of_nat i)) row.
Proof.
  intros Equal Code j x At.
  assert (Within : (j < List.length row)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  rewrite <- (advance b a i _ eq_refl), offset_add. apply Code.
  rewrite <- Equal in At. rewrite nth_error_firstn in At.
  rewrite (proj2 (Nat.ltb_lt _ _) Within) in At. rewrite nth_error_skipn in At.
  exact At.
Qed.

End X64OutputSteps.
Print Assumptions X64OutputSteps.direct_call X64OutputSteps.conditional.
