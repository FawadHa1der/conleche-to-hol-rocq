(** Exact packed-key probes do not inspect the record match callback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe.
Import ListNotations X64Words AguaL AguaLArenaProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExactProbe.
Theorem exact_probe_fuel fuel sl mt mt' q b n r j d :
  probeFuel fuel sl mt true q b n r j d=probeFuel fuel sl mt' true q b n r j d.
Proof.
  revert j d; induction fuel; intros j d; [reflexivity|].
  cbn [probeFuel probeMatch]; destruct (U d<?U n); [|reflexivity].
  destruct (eqb (probeValue sl b r j) (W 0)); [reflexivity|].
  unfold probeMatch; cbn [orb]; destruct (eqb (probeKey sl r j) q && true); [reflexivity|apply IHfuel].
Qed.
Theorem exact_probe sl mt mt' q b n r j d :
  probe sl mt true q b n r j d=probe sl mt' true q b n r j d.
Proof. apply exact_probe_fuel. Qed.
Print Assumptions exact_probe.
End AguaLArenaExactProbe.
