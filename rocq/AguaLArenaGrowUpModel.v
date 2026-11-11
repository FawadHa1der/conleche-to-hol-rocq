(** Finite nonwrapping upward probe model, using exactly the source guard
    and the original memory's raw generation/mark-tagged slot values. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpModel.
Definition upRead m a ob j := readWord m a (add ob (mul j (W 2))).
Definition upContinue bt n x j := (U bt<?U x) && ((U x<?halfModulus) && (U (add j (W 1))<?U n)).
Fixpoint upFuel fuel m a ob n bt j := match fuel with
| O=>j | Datatypes.S k=>if upContinue bt n (upRead m a ob j) j
    then upFuel k m a ob n bt (add j (W 1)) else j end.
Definition upProbe m a ob n bt j := upFuel (Z.to_nat (U n-U j)) m a ob n bt j.
Local Opaque U W add mul.
Theorem up_probe_equation m a ob n bt j : U j<U n ->
  upProbe m a ob n bt j=if upContinue bt n (upRead m a ob j) j
    then upProbe m a ob n bt (add j (W 1)) else j.
Proof.
  intro Bound; unfold upProbe; rewrite probe_budget_next by exact Bound; reflexivity.
Qed.
Theorem up_continue_next bt n x j : upContinue bt n x j=true -> U (add j (W 1))<U n.
Proof. unfold upContinue; rewrite !andb_true_iff; intros [Live [Unmarked Next]]; apply Z.ltb_lt; exact Next. Qed.
Theorem up_probe_bound m a ob n bt j : U j<U n -> U j<=U (upProbe m a ob n bt j)<U n.
Proof.
  unfold upProbe; generalize (Z.to_nat (U n-U j)) as fuel; intros fuel.
  revert j; induction fuel as [|fuel IH]; intros j Bound; [cbn [upFuel]; lia|].
  cbn [upFuel]; destruct (upContinue bt n (upRead m a ob j) j) eqn:Continue; [|lia].
  specialize (IH _ (up_continue_next bt n (upRead m a ob j) j Continue)).
  rewrite (probe_counter_next n j Bound) in IH; lia.
Qed.
Print Assumptions up_probe_bound.
End AguaLArenaGrowUpModel.
