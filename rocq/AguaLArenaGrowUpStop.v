(** The bounded upward model stops at a free/marked slot or the final slot;
    its finite budget cannot hide a still-enabled source iteration. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe AguaLArenaGrowUpModel.
Import X64Words AguaL AguaLArenaProbe AguaLArenaGrowUpModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpStop.
Local Opaque U W add mul.
Lemma up_fuel_stopped fuel m a ob n bt j : fuel=Z.to_nat (U n-U j) -> U j<U n ->
  upContinue bt n (upRead m a ob (upFuel fuel m a ob n bt j)) (upFuel fuel m a ob n bt j)=false.
Proof.
  revert j; induction fuel as [|fuel IH]; intros j Budget Bound.
  - pose proof (U_range j); pose proof (U_range n); lia.
  - cbn [upFuel]; destruct (upContinue bt n (upRead m a ob j) j) eqn:Continue; [|exact Continue].
    apply IH; [rewrite (probe_budget_next n j Bound) in Budget; injection Budget; auto|].
    apply (up_continue_next bt n (upRead m a ob j) j Continue).
Qed.
Theorem up_probe_stopped m a ob n bt j : U j<U n ->
  upContinue bt n (upRead m a ob (upProbe m a ob n bt j)) (upProbe m a ob n bt j)=false.
Proof. intro Bound; unfold upProbe; apply up_fuel_stopped; [reflexivity|exact Bound]. Qed.
Print Assumptions up_probe_stopped.
End AguaLArenaGrowUpStop.
