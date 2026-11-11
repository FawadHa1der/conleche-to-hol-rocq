(** Pinned kprobeW model for marked-entry reinsertion: wrap while crossing
    live unmarked slots, stop at the source/free/marked slot, abort at N steps. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaGrowUpModel.
Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaGrowUpModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertProbeModel.
Definition reinsertContinue m a ob i bt j := negb (eqb j i) &&
  ((U bt<?U (upRead m a ob j)) && (U (upRead m a ob j)<?halfModulus)).
Fixpoint reinsertProbeFuel fuel m a ob n i bt j d :=
  if reinsertContinue m a ob i bt j then
    match fuel with O=>None | Datatypes.S k=>
      if U d<?U n then reinsertProbeFuel k m a ob n i bt (probeNext n j) (add d (W 1)) else None end
  else Some j.
Definition reinsertProbe m a ob n i bt j d :=
  reinsertProbeFuel (Z.to_nat (U n-U d)) m a ob n i bt j d.
Local Opaque U W add mul.
Theorem reinsert_probe_equation m a ob n i bt j d : reinsertProbe m a ob n i bt j d=
  if reinsertContinue m a ob i bt j then
    if U d<?U n then reinsertProbe m a ob n i bt (probeNext n j) (add d (W 1)) else None
  else Some j.
Proof.
  unfold reinsertProbe; destruct (U d<?U n) eqn:Budget.
  - rewrite probe_budget_next by (apply Z.ltb_lt; exact Budget); cbn [reinsertProbeFuel].
    rewrite Budget; reflexivity.
  - apply Z.ltb_ge in Budget; replace (Z.to_nat (U n-U d)) with 0%nat by lia; reflexivity.
Qed.
Print Assumptions reinsert_probe_equation.
End AguaLArenaReinsertProbeModel.
