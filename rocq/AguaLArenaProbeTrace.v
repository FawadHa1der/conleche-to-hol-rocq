(** Complete stop/hit/miss trace for the actual word-level linear probe.
    A nonempty result names the encountered slot and counter; all earlier
    visits were occupied and failed the actual key/match test. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbeTrace.
Inductive ProbeTrace sl mt ex q b n r : word->word->list word->Prop :=
| TraceStop j d : U n<=U d -> ProbeTrace sl mt ex q b n r j d []
| TraceFree j d : U d<U n -> probeValue sl b r j=W 0 ->
    ProbeTrace sl mt ex q b n r j d [W 0;W 0;j;d]
| TraceHit j d : U d<U n -> probeValue sl b r j<>W 0 -> probeMatch sl mt ex q b r j=true ->
    ProbeTrace sl mt ex q b n r j d [W 1;sub (probeValue sl b r j) (W 1);j;d]
| TraceNext j d values : U d<U n -> probeValue sl b r j<>W 0 -> probeMatch sl mt ex q b r j=false ->
    ProbeTrace sl mt ex q b n r (probeNext n j) (add d (W 1)) values ->
    ProbeTrace sl mt ex q b n r j d values.
Theorem probe_fuel_trace fuel sl mt ex q b n r j d :
  fuel=Z.to_nat (U n-U d) -> ProbeTrace sl mt ex q b n r j d (probeFuel fuel sl mt ex q b n r j d).
Proof.
  revert j d; induction fuel as [|fuel IH]; intros j d Budget.
  - cbn [probeFuel]; apply TraceStop; lia.
  - cbn [probeFuel]; destruct (U d<?U n) eqn:Less; [apply Z.ltb_lt in Less|apply Z.ltb_ge in Less; apply TraceStop; exact Less].
    destruct (eqb (probeValue sl b r j) (W 0)) eqn:Free.
    + apply TraceFree; [exact Less|apply eqb_spec; exact Free].
    + apply eqb_false in Free; destruct (probeMatch sl mt ex q b r j) eqn:Match.
      * apply TraceHit; assumption.
      * apply TraceNext; [exact Less|exact Free|exact Match|apply IH].
        rewrite (probe_budget_next n d Less) in Budget; congruence.
Qed.
Theorem probe_trace sl mt ex q b n r j d : ProbeTrace sl mt ex q b n r j d (probe sl mt ex q b n r j d).
Proof. unfold probe; apply probe_fuel_trace; reflexivity. Qed.
Print Assumptions probe_trace.
End AguaLArenaProbeTrace.
