(** A finished source slot may be excluded from the remaining mark range;
    this is the exact invariant transition at the outer-loop increment. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaProbe AguaLArenaGrowUpModel AguaLArenaReinsertInvariant.
Import X64Words AguaLArenaProbe AguaLArenaGrowUpModel AguaLArenaReinsertInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertAdvance.
Theorem reins_advance a ob n upper bt c KP hs later m0 m i : U i<U upper ->
  ReinsInv a ob n upper bt c KP hs later m0 m i -> U (upRead m a ob i)<halfModulus ->
  ReinsInv a ob n upper bt c KP hs later m0 m (add i (W 1)).
Proof.
  intros More [Frame H0 H1 Slots Nodes] Done; constructor; try assumption.
  intros j J; destruct (Slots j J) as [Free|[Live|[Marked [Value [Bound [Key Location]]]]]];
    [left; exact Free|right; left; exact Live|].
  right; right; repeat split; try assumption.
  destruct Location as [[Lo Hi]|Later]; [left|right; exact Later].
  assert (Different:U i<>U j) by (intro Same; apply U_injective in Same; subst j; lia).
  rewrite (probe_counter_next upper i More); split; lia.
Qed.
Theorem reins_range_done a ob n upper bt c KP hs later m0 m i : U upper<=U i ->
  ReinsInv a ob n upper bt c KP hs later m0 m i -> ReinsInv a ob n upper bt c KP hs later m0 m upper.
Proof.
  intros Done Inv; apply reins_weaken with (upper:=upper) (later:=later) (i:=i); [exact Inv|].
  intros j [[Lo Hi]|Later]; [lia|right; exact Later].
Qed.
Print Assumptions reins_advance.
End AguaLArenaReinsertAdvance.
