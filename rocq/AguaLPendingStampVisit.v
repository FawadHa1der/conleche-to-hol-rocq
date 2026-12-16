(** The worker enters with stale stamps. Phase A seeds the nonempty
    range, then each completed check ends in an actual scratch_drop. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaCheckerSourceProgram
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingRange AguaLPendingItem
  AguaLPendingVisits AguaLPendingLqReset AguaLPendingStampCalls AguaLPendingStampInitial.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRange AguaLPendingItem AguaLPendingVisits
  AguaLPendingLqReset.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingStampVisit.

Local Opaque AguaCheckerSourceProgram invoke exec U W iwResetMemory pendingState.

Lemma item fuel index tag start returned final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending" [index;tag] start = Ok (returned,final) ->
  Cold (heap start) -> Cold (heap final).
Proof.
  intros Event Previous.
  destruct (item_exact _ _ _ _ _ _ Event) as
    (_ & _ & n & _ & _ & evs & entered & g & v & cvs & checkedState & dvs & dropped &
      Enter & _ & _ & Check & Drop & Last).
  pose proof (region_bounded _ (proj1 (proj2 (cold_region _ Previous)))) as Old.
  pose proof (bounded_frame _ _ (enter _ _ _ _ Enter) Old) as AtEnter.
  pose proof (AguaLPendingStampCalls.invoke_safe "check_value_group" _ _ _ _ _
    eq_refl Check AtEnter) as AtDrop.
  rewrite Last. exact (advance_cold _ _ (drop _ _ _ _ Drop) AtDrop).
Qed.

Theorem prefix tag lo hi initial final :
  Ordered tag lo hi initial final -> Cold initial -> Cold final.
Proof.
  intro Order. induction Order as [index m|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - exact (fun C => C).
  - intro C. apply IH. rewrite <- Heap in C. exact (item _ _ _ _ _ _ Item C).
Qed.

Theorem visit input pins m count last j pc v g k s t :
  Handoff input pins m count -> j < Z.to_nat (U count) ->
  Visit m count last j pc v g k s t -> Cold (iwResetMemory (heap s)).
Proof.
  intros Hand Inside (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  pose proof (AguaLPendingStampInitial.seeded_cold _ _ _ _ Hand ltac:(lia)) as Seed.
  pose proof (prefix _ _ _ _ _ Prefix Seed) as Previous.
  subst s. exact (cold_frame _ _ (iw_frame (heap entered))
    (cold_frame _ _ (enter _ _ _ _ Enter) Previous)).
Qed.

End AguaLPendingStampVisit.
Print Assumptions AguaLPendingStampVisit.item AguaLPendingStampVisit.prefix
  AguaLPendingStampVisit.visit.
