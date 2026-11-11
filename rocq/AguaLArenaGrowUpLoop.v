(** Complete original kupLoop execution agrees with the finite upward probe
    and preserves its exact heap and all other locals. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowUpCode AguaLArenaGrowUpModel AguaLArenaGrowUpStep.
Import X64Words AguaL AguaLArenaGrowUpCode AguaLArenaGrowUpModel AguaLArenaGrowUpStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpLoop.
Definition upProbeAt sa s := upProbe (heap s) (tierA sa (locals s 0)) (locals s 5) (locals s 1) (locals s 14) (locals s 12).
Local Opaque U W add mul.
Lemma up_probe_step sa s : UpLoaded sa s -> U (locals s 12)<U (locals s 1) ->
  upContinue (locals s 14) (locals s 1) (locals s 7) (locals s 12)=true ->
  upProbeAt sa s=upProbeAt sa (upBodyState sa s).
Proof.
  intros Loaded Bound Continue; unfold upProbeAt at 1; rewrite up_probe_equation by exact Bound.
  rewrite <-Loaded,Continue; reflexivity.
Qed.
Theorem up_loop_success p fuel sa s r t : U (locals s 12)<U (locals s 1) -> UpLoaded sa s ->
  exec p fuel (upLoop sa) s=Ok (r,t) ->
  r=Normal /\ heap t=heap s /\
  (forall j,j<>7%nat -> j<>12%nat -> locals t j=locals s j) /\
  locals t 12=upProbeAt sa s /\ UpLoaded sa t.
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Bound Loaded Run; [discriminate|].
  change (step p (exec p fuel) (upLoop sa) s=Ok (r,t)) in Run.
  cbn [upLoop step] in Run; rewrite up_guard_value in Run; cbn [bind] in Run.
  destruct (upContinue (locals s 14) (locals s 1) (locals s 7) (locals s 12)) eqn:Continue; cbn [bind] in Run.
  - destruct (step p (exec p fuel) (upBody sa) s) as [[signal mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (up_body_success p (exec p fuel) sa s signal mid Body) as [Signal State]; subst signal mid.
    change (exec p fuel (upLoop sa) (upBodyState sa s)=Ok (r,t)) in Run.
    assert (Next:U (locals (upBodyState sa s) 12)<U (locals (upBodyState sa s) 1)).
    { apply (up_continue_next (locals s 14) (locals s 1) (locals s 7) (locals s 12) Continue). }
    destruct (IH _ _ _ Next (up_body_loaded sa s) Run) as [Signal [Heap [Frame [Probe Ready]]]].
    split; [exact Signal|]; split; [exact Heap|]; split.
    + intros j Seven Twelve; rewrite Frame,up_body_other by assumption; reflexivity.
    + split; [rewrite (up_probe_step sa s Loaded Bound Continue); exact Probe|exact Ready].
  - inversion Run; subst r t; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
    split; [|exact Loaded]; unfold upProbeAt; rewrite up_probe_equation by exact Bound.
    rewrite <-Loaded,Continue; reflexivity.
Qed.
Print Assumptions up_loop_success.
End AguaLArenaGrowUpLoop.
