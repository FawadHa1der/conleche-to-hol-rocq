(** The reply contains the state *after* the real CALL. For a marked
    result continue there, without re-initializing either the heap or
    registers. Otherwise the reply has already reached the external RET. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Ownership X64CodeOverlay X64AbiOverlay
  X64InternalImage X64TextImage X64ExecutionBound X64NumericExecution
  X64ReplyRows X64ReplyRoute X64ActualOwnership X64ActualReply
  X64SeqHost X64SeqNumeric
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiSequential
  AguaLDriverNextState AguaLDriverFirstReturned AguaLDriverSecondReturned
  AguaLTrampolineExit AguaLDriverSource AguaLDriverObservation
  AguaLCheckerGuarded AguaLLoadedDriver AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult
  AguaL AguaCheckerTable AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Memory X64Ownership X64CodeOverlay X64AbiOverlay
  X64InternalImage X64TextImage X64ExecutionBound X64NumericExecution
  X64ReplyRows X64ReplyRoute X64ActualOwnership X64ActualReply
  X64SeqHost X64SeqNumeric
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiSequential
  AguaLDriverNextState AguaLDriverFirstReturned AguaLDriverSecondReturned
  AguaLTrampolineExit AguaLDriverSource AguaLDriverObservation
  AguaLCheckerGuarded AguaLLoadedDriver AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64SeqReturn.

Local Opaque Nat.pow checkerTable checkerText checkerDriverFirst checkerDriverSecond
  checkerDriverResult numericExecute driverSecondState.

Lemma saved_at_call b base sp d target u :
  DriverPreserved checkerTable base sp d target (tested u) ->
  Saved base d (second b u).
Proof.
  intros [_ Base BX V12 V13 V14 BP _ _]. unfold Saved, second.
  repeat split; rewrite driver_second_preserved_register by discriminate; assumption.
Qed.

Lemma marked_layout G H input pins vs m value :
  checkerDriverFirst input pins = AguaL.Ok (vs,m) ->
  value = hd (W 0) vs -> halfModulus <= U value ->
  DriverLayout G H (checkerDriverFirst input pins) = H.
Proof.
  intros First Value Large. unfold DriverLayout. rewrite First. cbn beta iota zeta.
  rewrite <- Value, (proj2 (Z.ltb_ge _ _) Large). reflexivity.
Qed.

Lemma numeric_post (P Q : state -> Prop) s :
  Terminates numericExecute P s -> (forall t, P t -> Q t) ->
  Terminates numericExecute Q s.
Proof.
  intros Run Post. induction Run as [s Stop|s R Step More IH].
  - apply stops. exact (Post s Stop).
  - eapply advances; [exact Step|exact IH].
Qed.

Theorem routed_return b base size ip pp sp input pins d target f :
  0 <= b -> 2633170+b < wordModulus ->
  LoadedImage (checkerImage b) (dmem d) ->
  AbiImageApart (checkerImage b) base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target d ->
  CheckerFits size input pins ->
  Keeps d (machine f) ->
  Routed b base size ip pp sp input pins d target f ->
  Terminates numericExecute
    (fun t => CheckerReturn b base size ip pp sp input pins d target t /\
      DriverOutcome d target input pins t) f.
Proof.
  intros Low High Original Apart Call Fits Own [Direct|Marked].
  - apply stops. exact Direct.
  - destruct Marked as
      (_ & Image & Seq & Words & Zero & u & vs & m & At & _ & Preserved &
       First & _ & _ & Value & Large & _ & _ & Heap & Result).
    subst f.
    pose proof (second_numeric b base size ip pp sp input pins target d (second b u) m
      Low High Original Image Apart Call (proj1 Fits) Seq Heap Words Own
      (saved_at_call b base sp d target u Preserved) Zero) as Run.
    refine (numeric_post _ _ _ Run _).
    intros t [Loaded Final].
    assert (Return : ReturnedAt (DriverLayout
      (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
      (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins))
      sp d target (checkerDriverResult input pins) t).
    { assert (transport : forall G H r z,
        G = H -> r = z -> ReturnedAt H sp d target z t -> ReturnedAt G sp d target r t).
      { intros G H r z -> -> Post. exact Post. }
      exact (transport _ _ _ _
        (marked_layout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
          (seqLayout checkerTable base 240 241 242 132)
          input pins vs m (regs u RAX) First Value Large) Result Final). }
    pose proof (driver_verdict base ip pp sp input pins d target t Return) as Verdict.
    assert (Post : CheckerReturn b base size ip pp sp input pins d target t).
    { split.
      - split; [exact Loaded|]. split; [exact Return|].
        split; [|intros _; exact Fits]. intros Status Word.
        exact (proj2 (proj1 (proj2 Verdict) (conj Status Word))).
      - split; [|exact Verdict].
        exact (text_retained (1500476+b) checkerText (dmem (machine t))
          ltac:(lia) ltac:(rewrite checker_extent; lia) Loaded). }
    exact (conj Post (driver_outcome b base size ip pp sp input pins d target t Call Post)).
Qed.
End X64SeqReturn.
