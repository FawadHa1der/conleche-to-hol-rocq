(** Pair each native path with the corresponding source observation.
    Source fuel counts interpreter depth. R14 counts native burns. We
    compute each budget separately, including the last false loop test. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CheckModeEntry X64CheckAPinBytes
  X64PinFrame X64CheckAPinStart X64PinLoopFrame X64PinLoopExit X64PinLoopRun
  AguaL AguaLPinPrefix AguaLPhysicalLayout AguaLPhysicalCallPush AguaLCheckLoadedCapacity
  AguaLCheckLoadedPins AguaCheckerTable AguaCheckerInlinedData AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64CheckModeEntry X64CheckAPinBytes
  X64PinFrame X64CheckAPinStart X64PinLoopFrame X64PinLoopExit X64PinLoopRun
  AguaLPhysicalLayout AguaLPhysicalCallPush AguaLCheckLoadedCapacity AguaLCheckLoadedPins.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PinObservation.
Local Opaque loaded checkerTable AguaCheckerInlinedData0001 AguaCheckerInlinedProgram
  pinRun loopSteps presizeContinuation.

Lemma compare_mismatch j pins rom f :
  Mismatch pins rom j ->
  comparePins rom pins f = if (j <? f)%nat then Some false else None.
Proof.
  revert pins rom f. induction j as [|j IH]; intros pins rom f [Same [x [y [X [Y Ne]]]]].
  - destruct pins as [|a xs]; [discriminate|]. destruct rom as [|b ys]; [discriminate|].
    cbn in X,Y. injection X as A. injection Y as B. subst a b.
    destruct f as [|f]; [reflexivity|]. cbn [comparePins].
    assert (Diff : eqb (W (UB x)) (W (UB y)) = false).
    { apply eqb_false. intro Equal. apply AguaLPinPrefix.byte_word_injective in Equal.
      subst x. contradiction. }
    rewrite Diff. reflexivity.
  - destruct (Same 0%nat ltac:(lia)) as [v [P R]].
    destruct pins as [|a xs]; [discriminate|]. destruct rom as [|b ys]; [discriminate|].
    cbn in P,R. injection P as A. injection R as B. subst a b.
    destruct f as [|f]; [reflexivity|]. cbn [comparePins]. rewrite eqb_refl.
    apply (IH xs ys f). split.
    + intros k K. exact (Same (Datatypes.S k) ltac:(lia)).
    + exists x,y. exact (conj X (conj Y Ne)).
Qed.

Definition checkResult input pins k :=
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check"%string [] (loaded input pins).

Definition PinObservation b G input pins initial out :=
  let m := loaded input pins in
  if Z.of_nat (List.length pins) <? 21375 then
    pc out = pinErrorPC b /\ (forall k, checkResult input pins k = AguaL.Error (AguaL.Aborted (W 0)))
  else
    pc out = pinOffset b 61 /\
    ((exists extra, pins = AguaCheckerInlinedData0001 ++ extra /\
        pinRun b loopSteps (ReachedPresize b G m (machine out)) out /\
        forall k, checkResult input pins k =
          if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k)) then presizeContinuation input pins initial k
          else AguaL.Error AguaL.OutOfFuel) \/
     (exists j, (j < List.length AguaCheckerInlinedData0001)%nat /\
        Mismatch pins AguaCheckerInlinedData0001 j /\
        pinRun b (j*17+13) (PinFailed b G m j) out /\
        forall k, checkResult input pins k =
          if (j <? Datatypes.S (Datatypes.S k))%nat then AguaL.Error (AguaL.Aborted (W 0))
          else AguaL.Error AguaL.OutOfFuel)).

Lemma pin_observation b G sp ready input pins before initial d :
  LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus ->
  AtCheckA b G sp ready (loaded input pins) before initial ->
  CallRoom G d ->
  let t := pinCompared (pinInit d) (List.length pins) in
  PinFrame G (loaded input pins) t -> PinImage b (dmem t) ->
  PinObservation b G input pins initial
    (State t (if Z.of_nat (List.length pins) <? 21375 then pinErrorPC b else pinOffset b 61)).
Proof.
  intros Layout Table Apart Fit At Room t Frame Bytes.
  unfold PinObservation. cbn zeta.
  destruct (Z.of_nat (List.length pins) <? 21375) eqn:Short.
  - split; [reflexivity|]. apply Z.ltb_lt in Short. intro k.
    exact (short_pins_abort b G sp ready input pins before initial k At Short).
  - split; [reflexivity|]. apply Z.ltb_ge in Short.
    pose proof pin_rom_size as Size.
    assert (Length : (List.length AguaCheckerInlinedData0001 <= List.length pins)%nat) by lia.
    pose proof (pin_loop_init G (loaded input pins) d (List.length pins) Frame Room) as First.
    destruct (compare_prefix AguaCheckerInlinedData0001 pins Length)
      as [[extra Match]|[j [Bound Bad]]].
    + left. exists extra. split; [exact Match|]. split.
      * exact (pin_match b G input pins extra t Layout Table Apart Fit Match First Bytes).
      * intro k. exact (equal_pins_resume b G sp ready input pins before initial k extra At Fit Match).
    + right. exists j. split; [exact Bound|]. split; [exact Bad|]. split.
      * exact (pin_mismatch b G input pins j t Layout Table Apart Fit
          ltac:(now rewrite <- pin_length_nat)
          Bound Bad First Bytes).
      * intro k. unfold checkResult. rewrite (after_pins b G sp ready input pins before initial k At Fit).
        unfold pinDecision. rewrite (proj2 (Nat.ltb_ge _ _) Length), (compare_mismatch j _ _ _ Bad).
        destruct (j <? Datatypes.S (Datatypes.S k))%nat; reflexivity.
Qed.
End X64PinObservation.
Print Assumptions X64PinObservation.pin_observation.
