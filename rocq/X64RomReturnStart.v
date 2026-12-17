(** ThroughFind retains the presize postcondition but drops the earlier
    RSP measurement. The two properties are universal over the same
    effect tree, including each Undefined choice. Join them pointwise. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupGuardBytes X64SetupTailBytes
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes
  X64CapBodyBytes X64CheckAPinBytes X64PresizeBodyBytes X64DriverPresize
  X64DriverPresizeReturn X64DriverInternCall X64DriverRomBlock
  AguaLPhysicalLayout AguaLAbiLayout AguaCheckerTable.
Import X64Words X64 X64SetupGuardBytes X64SetupTailBytes
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes
  X64CapBodyBytes X64CheckAPinBytes X64PresizeBodyBytes X64DriverPresize
  X64DriverPresizeReturn X64DriverInternCall X64DriverRomBlock
  AguaLPhysicalLayout AguaLAbiLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomReturnStart.

Lemma all_both (P Q R : state -> Prop) (e : effect state) :
  (forall t, P t -> Q t -> R t) -> All P e -> All Q e -> All R e.
Proof.
  intro K.
  induction e as [t| |a n e IH|a n e IH|p q e IH|m a n k IH|m a n v k IH|k IH];
    cbn [All].
  - exact (K t).
  - intros F _. exact F.
  - assumption.
  - assumption.
  - assumption.
  - intros F _. exact F.
  - intros F _. exact F.
  - intros L N i. exact (IH i (L i) (N i)).
Qed.

Definition Join (f : (state -> Prop) -> state -> Prop) :=
  forall (P Q R : state -> Prop) s, (forall t, P t -> Q t -> R t) ->
    f P s -> f Q s -> f R s.

Local Ltac join_steps n :=
  unfold Join; intros P Q R s K; revert s; induction n as [|k IH]; intros s L N;
  [exact (K s L N)|refine (all_both _ _ _ _ IH L N)].

Lemma guard_join b n : Join (guardRun b n).
Proof. join_steps n. Qed.
Lemma tail_join b n : Join (tailRun b n).
Proof. join_steps n. Qed.
Lemma prologue_join n : Join (prologueRun n).
Proof. join_steps n. Qed.
Lemma call_join b n : Join (callRun b n).
Proof. join_steps n. Qed.
Lemma mode_join b n : Join (checkModeRun b n).
Proof. join_steps n. Qed.
Lemma cap_join b n : Join (capRun b n).
Proof. join_steps n. Qed.
Lemma body_join b n : Join (bodyRun b n).
Proof. join_steps n. Qed.
Lemma pin_join b n : Join (pinRun b n).
Proof. join_steps n. Qed.

Local Opaque guardRun tailRun prologueRun callRun checkModeRun capRun bodyRun pinRun.

Lemma reaches_both b d (P Q R : state -> state -> Prop) :
  (forall a s, P a s -> Q a s -> R a s) ->
  ReachesPresize b d P -> ReachesPresize b d Q -> ReachesPresize b d R.
Proof.
  unfold ReachesPresize. intros K L N.
  refine (guard_join b _ _ _ _ _ _ L N). intros stores A1 B1.
  refine (tail_join b _ _ _ _ _ _ A1 B1). intros entry A2 B2.
  refine (prologue_join _ _ _ _ _ _ A2 B2). intros before A3 B3.
  refine (call_join b _ _ _ _ _ _ A3 B3). intros final A4 B4.
  refine (mode_join b _ _ _ _ _ _ A4 B4). intros initial A5 B5.
  refine (cap_join b _ _ _ _ _ _ A5 B5). intros start A6 B6.
  refine (body_join b _ _ _ _ _ _ A6 B6). intros returned A7 B7.
  refine (pin_join b _ _ _ _ _ _ A7 B7). intros out A8 B8.
  exact (pin_join b _ _ _ _ out (K initial) A8 B8).
Qed.
Local Opaque ReachesPresize.

Definition PresizeDistance G (_ : state) (s : state) :=
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752.

Theorem measured b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReachesPresize b d (PresizeDistance G).
Proof.
  intros Inputs Low High G. unfold ReaderInputs in Inputs.
  destruct Inputs as (Call & Size & Input & Pins & _ & Code & Mode & Guard & Stores & Placement &
    Loaded & Dispatch & Image & Outside & Cap & Place & Body & BodyPlace & Pin & PinPlace &
    Equal & Total & TotalPlace & _).
  assert (Fits : TotalFits b) by (unfold TotalFits; lia).
  pose proof (checker_through_presize b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    Cap Place Body BodyPlace Pin PinPlace Equal Total TotalPlace) as Run.
  eapply reaches_post; [|exact Run].
  intros initial s [_ [_ [_ [Dist _]]]]. exact Dist.
Qed.

End X64RomReturnStart.
