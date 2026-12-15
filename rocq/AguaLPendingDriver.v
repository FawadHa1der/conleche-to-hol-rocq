(** A machine ACCEPT forces both original phases, on the same input,
    same pending count and same heap. Handoff retains the actual install
    fold and the call to check_pending_go. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64NumericExecution
  AguaL AguaLAbiLayout AguaLDriverSource AguaLDriverPhases
  AguaLPendingMarker AguaLPendingPhaseB AguaLNumericChecker
  AguaCheckerDriverAcceptance.
Import ListNotations X64Words X64 X64NumericExecution AguaLAbiLayout
  AguaLDriverSource AguaLDriverPhases AguaLPendingMarker AguaLPendingPhaseB
  AguaLNumericChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingDriver.

(** Keep the interpreter and its unary fuel abstract while specializing
    the phase A result. Only the wrapper needs to unfold here. *)
Local Opaque abiFuelM AguaL.run.

Lemma classified input pins values m :
  phaseA input pins = AguaL.Ok (values,m) ->
  values = [W 1] \/ (Installed abiFuelM m /\ exists n, pending m n /\ values = [marker n]).
Proof.
  unfold phaseA. exact (phase_a input pins 8%nat (W 3) abiFuelM [W 0] values m).
Qed.

Lemma one_low : (U (W 1) <? halfModulus) = true.
Proof. rewrite U_W. reflexivity. Qed.
Lemma reject_distinct : W 1 <> checkerAccept.
Proof.
  intro Same. apply (f_equal U) in Same.
  unfold checkerAccept in Same. rewrite !U_W in Same. discriminate.
Qed.
Local Opaque phaseA phaseB checkerAccept U W marker.

Definition Handoff input pins m n :=
  phaseA input pins = AguaL.Ok ([marker n],m) /\
  Installed abiFuelM m /\ pending m n.

Lemma forwarded input pins m n :
  Handoff input pins m n -> phases input pins = phaseB n m.
Proof.
  intros [First [_ [_ Small]]]. destruct (marker_spec n Small) as [Value Count].
  assert (High : (U (marker n) <? halfModulus) = false).
  { apply Z.ltb_ge. rewrite Value. clear - n. pose proof (U_range n). lia. }
  unfold phases. rewrite First. cbn [DriverResult hd]. rewrite High, Count. reflexivity.
Qed.

(** Final is the actual last source heap. A frontend rejection returns
    directly. All other successful results come through phase B. *)
Theorem completed input pins values final :
  phases input pins = AguaL.Ok (values,final) <->
  (phaseA input pins = AguaL.Ok ([W 1],final) /\ values = [W 1]) \/
  (exists m n, Handoff input pins m n /\ PendingRun m n final /\ values = [checkerAccept]).
Proof.
  split.
  - intro Run.
    destruct (phaseA input pins) as [[vs m]|e] eqn:First.
    + destruct (classified _ _ _ _ First) as [Rejected|[InstalledA (n & Count & Word)]].
      * subst vs. unfold phases in Run. rewrite First in Run. cbn [DriverResult hd] in Run.
        rewrite one_low in Run. injection Run as Words Heap. subst values final.
        left. exact (conj eq_refl eq_refl).
      * subst vs. assert (Hand : Handoff input pins m n) by exact (conj First (conj InstalledA Count)).
        rewrite (forwarded _ _ _ _ Hand) in Run.
        destruct (proj1 (phaseB_iff m n values final (proj1 Count)) Run) as [Value Call].
        right. exists m,n. exact (conj Hand (conj Call Value)).
    + unfold phases in Run. rewrite First in Run.
      cbn [DriverResult] in Run. discriminate Run.
  - intros [[First Rejected]|(m & n & Hand & Call & Accepted)].
    + subst values. unfold phases. rewrite First. cbn [DriverResult hd]. rewrite one_low. reflexivity.
    + rewrite (forwarded _ _ _ _ Hand).
      exact (proj2 (phaseB_iff m n values final (proj1 (proj2 (proj2 Hand))))
        (conj Accepted Call)).
Qed.

Definition CompletedPending input pins :=
  exists m n final, Handoff input pins m n /\ PendingRun m n final.

Theorem source_accept input pins :
  CheckerDriverSourceAccepts input pins <-> CompletedPending input pins.
Proof.
  split.
  - intro Accepted. destruct (proj1 (checker_phases_accept input pins) Accepted)
      as (values & final & Run & Head).
    destruct (proj1 (completed input pins values final) Run) as [[_ Reject]|(m & n & Hand & Call & _)].
    + subst values. exact (False_rect _ (reject_distinct Head)).
    + exists m,n,final. exact (conj Hand Call).
  - intros (m & n & final & Hand & Call).
    apply (proj2 (checker_phases_accept input pins)).
    exists [checkerAccept],final. split; [|reflexivity].
    apply (proj2 (completed input pins [checkerAccept] final)). right. exists m,n. exact (conj Hand (conj Call eq_refl)).
Qed.

Theorem register_accept bias base size ip pp sp input pins initial target s :
  CheckerReturn bias base size ip pp sp input pins initial target s ->
  ((regs (machine s) RDX = W 0 /\ regs (machine s) RAX = checkerAccept) <->
   (regs (machine s) RDX <> W 1 /\ CompletedPending input pins)).
Proof.
  intro Return. pose proof (proj2 (proj2 (proj2 Return))) as Registers.
  split.
  - intro Accepted. destruct (proj1 Registers Accepted) as [Active Source].
    exact (conj Active (proj1 (source_accept input pins) Source)).
  - intros [Active Pending]. exact (proj2 Registers
      (conj Active (proj2 (source_accept input pins) Pending))).
Qed.
End AguaLPendingDriver.
Print Assumptions AguaLPendingDriver.completed.
Print Assumptions AguaLPendingDriver.register_accept.
