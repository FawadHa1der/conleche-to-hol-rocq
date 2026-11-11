(** Complete actual wrapped reinsertion probe, with budget-abort behavior
    explicit in the finite model and checked reads retained in execution. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaReinsertProbeModel
  AguaLArenaReinsertProbeCode AguaLArenaReinsertProbeStep.
Import X64Words AguaL AguaLArenaReinsertProbeModel AguaLArenaReinsertProbeCode AguaLArenaReinsertProbeStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertProbeLoop.
Definition reinsertProbeAt sa s := reinsertProbe (heap s) (tierA sa (locals s 0)) (locals s 5)
  (locals s 1) (locals s 3) (locals s 14) (locals s 12) (locals s 13).
Definition reinsertContinueAt sa s := reinsertContinue (heap s) (tierA sa (locals s 0))
  (locals s 5) (locals s 3) (locals s 14) (locals s 12).
Local Opaque U W add mul.
Lemma reinsert_probe_step sa s : reinsertContinueAt sa s=true -> U (locals s 13)<U (locals s 1) ->
  reinsertProbeAt sa s=reinsertProbeAt sa (reinsertAdvanceState s).
Proof.
  intros Continue Budget; unfold reinsertProbeAt at 1; rewrite reinsert_probe_equation.
  fold (reinsertContinueAt sa s).
  rewrite Continue,(proj2 (Z.ltb_lt _ _) Budget); reflexivity.
Qed.
Theorem reinsert_probe_success p fuel sa s r t : exec p fuel (reinsertProbeLoop sa) s=Ok (r,t) ->
  r=Normal /\ heap t=heap s /\
  (forall j,j<>12%nat -> j<>13%nat -> locals t j=locals s j) /\
  reinsertProbeAt sa s=Some (locals t 12) /\ reinsertContinueAt sa t=false.
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) (reinsertProbeLoop sa) s=Ok (r,t)) in Run.
  cbn [reinsertProbeLoop step] in Run; destruct (evalC (reinsertProbeGuard sa) s) as [test|err] eqn:Test;
    cbn [bind] in Run; [|discriminate].
  pose proof (reinsert_guard_value sa s test Test) as Value; fold (reinsertContinueAt sa s) in Value.
  destruct test.
  - destruct (step p (exec p fuel) reinsertProbeBody s) as [[signal mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (reinsert_body_success p (exec p fuel) s signal mid Body) as [Budget [Signal State]]; subst signal mid.
    change (exec p fuel (reinsertProbeLoop sa) (reinsertAdvanceState s)=Ok (r,t)) in Run.
    destruct (IH _ _ _ Run) as [Signal [Heap [Frame [Model Stopped]]]].
    split; [exact Signal|]; split; [exact Heap|]; split.
    + intros j Cursor Count; rewrite Frame,reinsert_advance_other by assumption; reflexivity.
    + split; [rewrite (reinsert_probe_step sa s (eq_sym Value) Budget); exact Model|exact Stopped].
  - inversion Run; subst r t; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split.
    + unfold reinsertProbeAt; rewrite reinsert_probe_equation; fold (reinsertContinueAt sa s); rewrite <-Value; reflexivity.
    + symmetry; exact Value.
Qed.
Print Assumptions reinsert_probe_success.
End AguaLArenaReinsertProbeLoop.
