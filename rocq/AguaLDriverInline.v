(** Transport the complete two-call driver through the proved inliner.
    Fuel exhaustion remains explicit status1; otherwise the actual first
    heap and optional second result correspond to the original program. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCompilerOutcome AguaLTrampolineExit
  AguaLInlineRun AguaLInlineOutcome AguaLDriverSource.
Import ListNotations X64Words X64 AguaLCompilerOutcome AguaLTrampolineExit AguaLInlineRun AguaLInlineOutcome AguaLDriverSource.
Unset Implicit Arguments.
Module AguaLDriverInline.
Theorem driver_result_ref firstSource firstTarget secondSource secondTarget :
  RunRef firstSource firstTarget -> (forall hi m,RunRef (secondSource hi m) (secondTarget hi m)) ->
  RunRef (DriverResult firstSource secondSource) (DriverResult firstTarget secondTarget).
Proof.
  intros First Second; destruct firstTarget as [[vs m]|err].
  - cbn [RunRef] in First; subst firstSource; cbn [DriverResult].
    destruct (Z.ltb (U (hd (W 0) vs)) halfModulus).
    + apply run_ref_refl.
    + apply Second.
  - destruct err; cbn [DriverResult RunRef] in *; try exact I; subst firstSource; reflexivity.
Qed.
Theorem driver_outcome_ref a b firstSource firstTarget secondSource secondTarget d :
  RunRef firstSource firstTarget -> (forall hi m,RunRef (secondSource hi m) (secondTarget hi m)) ->
  ProgramOutcome (DriverLayout a b firstTarget) (DriverResult firstTarget secondTarget) d ->
  ProgramOutcome (DriverLayout a b firstSource) (DriverResult firstSource secondSource) d.
Proof.
  intros First Second [Resource|Outcome]; [left; exact Resource|].
  destruct firstTarget as [[vs m]|err].
  - cbn [RunRef] in First; subst firstSource.
    eapply outcome_run_ref; [eapply driver_result_ref; [apply run_ref_refl|exact Second]|right; exact Outcome].
  - destruct err; [exact (False_rect _ Outcome)| | |]; cbn [RunRef] in First; subst firstSource; right; exact Outcome.
Qed.
Theorem driver_returned_ref a b sp original target firstSource firstTarget secondSource secondTarget s :
  RunRef firstSource firstTarget -> (forall hi m,RunRef (secondSource hi m) (secondTarget hi m)) ->
  ReturnedAt (DriverLayout a b firstTarget) sp original target (DriverResult firstTarget secondTarget) s ->
  ReturnedAt (DriverLayout a b firstSource) sp original target (DriverResult firstSource secondSource) s.
Proof.
  intros First Second [PC Return]; split; [exact PC|].
  destruct Return; constructor; try assumption; eapply driver_outcome_ref; [exact First|exact Second|exact returned_outcome0].
Qed.
Theorem driver_eventually_ref executable a b sp original target firstSource firstTarget secondSource secondTarget s :
  RunRef firstSource firstTarget -> (forall hi m,RunRef (secondSource hi m) (secondTarget hi m)) ->
  Eventually executable (ReturnedAt (DriverLayout a b firstTarget) sp original target (DriverResult firstTarget secondTarget)) s ->
  Eventually executable (ReturnedAt (DriverLayout a b firstSource) sp original target (DriverResult firstSource secondSource)) s.
Proof.
  intros First Second Run; eapply eventually_weaken; [intros final Return; eapply driver_returned_ref; eassumption|exact Run].
Qed.
Print Assumptions driver_eventually_ref.
End AguaLDriverInline.
