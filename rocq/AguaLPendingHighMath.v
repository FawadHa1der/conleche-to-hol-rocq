(** Result lengths provide the new cursor in the five limb operations.
    The unary traces include the real final intern and every intermediate
    cursor. No high payload agreement is used to bound a new row. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchemas AguaLArenaPool AguaLPendingScratchPool
  AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLPendingPoolSites AguaLPendingHighFrame AguaLPendingHighIntern
  AguaLPendingWorkerLimb AguaLPendingWorkerUnary AguaLPendingWorkerLimbSites AguaLPendingWorkerPoolPayload.
Import ListNotations X64Words AguaL AguaLArenaSchemas AguaLArenaPool AguaLPendingScratchPool
  AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighMath.
Local Notation P := AguaCheckerSourceProgram.

Module H := AguaLPendingWorkerPoolPayload.
Module F := AguaLPendingHighFrame.
Module L := AguaLPendingWorkerLimb.
Module A := AguaLPendingWorkerUnary.
Module Sites := AguaLPendingPoolSites.
Local Opaque AguaCheckerSourceProgram invoke run exec W U.

Definition later := AguaLPendingWorkerLimbSites.remaining.
Definition limb f := existsb (String.eqb f)
  ["nat_add";"nat_sub";"nat_land";"nat_lor";"nat_xor"].
Lemma parts f : Sites.arithmetic f = true ->
  later f = true \/ limb f = true \/ f = "nat_succ_lit" \/ f = "nat_pred_lit".
Proof.
  intro Arith. unfold Sites.arithmetic in Arith. rewrite !orb_true_iff in Arith.
  destruct Arith as [[[Binary|Pow]|Pred]|Succ].
  - unfold Sites.binary in Binary. apply existsb_exists in Binary as [g [Member Equal]].
    apply String.eqb_eq in Equal. subst f.
    destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]; subst g;
      first [left; reflexivity | right; left; reflexivity].
  - apply String.eqb_eq in Pow. subst f. left. reflexivity.
  - apply String.eqb_eq in Pred. right. right. right. exact Pred.
  - apply String.eqb_eq in Succ. right. right. left. exact Succ.
Qed.

Lemma later_call f : later f = true -> F.callee f = true.
Proof.
  intro Later. unfold later, AguaLPendingWorkerLimbSites.remaining in Later. apply existsb_exists in Later as [g [Member Equal]].
  apply String.eqb_eq in Equal. subst f.
  destruct Member as [E|[E|[E|[E|[E|[]]]]]]; subst g; reflexivity.
Qed.

Lemma steps k f values m vs t :
  limb f = true -> List.length values = Sites.arity f ->
  run P k f values m = Ok (vs,t) -> Upper m -> High m ->
  U (poolTop t) = U (poolTop m) + U (hd (W 0) vs).
Proof.
  intros Good Len Run Small Hot. unfold limb in Good.
  apply existsb_exists in Good as [g [Member Equal]]. apply String.eqb_eq in Equal. subst f.
  destruct Member as [E|[E|[E|[E|[E|[]]]]]]; subst g;
    change (List.length values = 4%nat) in Len;
    destruct values as [|a [|b [|c [|d [|e rest]]]]]; try discriminate Len.
  - exact (proj2 (L.binary _ _ _ _ _ _ _ _ _ _ L.addition Run Small Hot)).
  - exact (proj2 (L.binary _ _ _ _ _ _ _ _ _ _ L.subtraction Run Small Hot)).
  - exact (proj2 (L.binary _ _ _ _ _ _ _ _ _ _ L.conjunction Run Small Hot)).
  - exact (proj2 (L.binary _ _ _ _ _ _ _ _ _ _ L.disjunction Run Small Hot)).
  - exact (proj2 (L.binary _ _ _ _ _ _ _ _ _ _ L.exclusive Run Small Hot)).
Qed.
Lemma trace op a b m t :
  F.callee op = true -> A.Trace op a b m t -> H.Bounded m -> H.Bounded t.
Proof.
  intros Plain (h & n & k & ws & _ & Top & Next & Intern & q & rs & Run) Before.
  pose proof (F.returned _ _ _ _ _ _ Plain Run) as Middle.
  refine (AguaLPendingHighIntern.run_pair CLit k (add (poolTop m) (W 1)) n h ws t
    (or_intror eq_refl) Intern _ _).
  - intro Positive. rewrite Top,Next. apply Z.le_refl.
  - refine (carry _ _ (F.chain m (A.initial m) h (F.one m (W 1)) Middle) _ Before).
    rewrite Top. pose proof (U_range n). lia.
Qed.

Theorem bounded k f values m vs t :
  Sites.arithmetic f = true -> List.length values = Sites.arity f ->
  run P k f values m = Ok (vs,t) -> Upper m -> High m ->
  (later f = true -> U (poolTop m) <= U (poolTop t)) ->
  H.Bounded m -> H.Bounded t.
Proof.
  intros Arith Len Run Small Hot More Before.
  destruct (parts _ Arith) as [Later|[Limb|[Succ|Pred]]].
  - exact (carry _ _ (F.returned _ _ _ _ _ _ (later_call _ Later) Run) (More Later) Before).
  - pose proof (steps _ _ _ _ _ _ Limb Len Run Small Hot) as Top.
    assert (Plain : F.callee f = true).
    { unfold limb in Limb. apply existsb_exists in Limb as [g [Member Equal]].
      apply String.eqb_eq in Equal. subst f.
      destruct Member as [E|[E|[E|[E|[E|[]]]]]]; subst g; reflexivity. }
    apply (carry _ _ (F.returned _ _ _ _ _ _ Plain Run)); [|exact Before].
    rewrite Top. pose proof (U_range (hd (W 0) vs)). lia.
  - subst f. change (List.length values = 2%nat) in Len.
    destruct values as [|a [|b [|c rest]]]; try discriminate Len.
    exact (trace "nat_add" a b _ _ eq_refl (A.succ _ _ _ _ _ _ Run Small Hot) Before).
  - subst f. change (List.length values = 2%nat) in Len.
    destruct values as [|a [|b [|c rest]]]; try discriminate Len.
    exact (trace "nat_sub" a b _ _ eq_refl (A.pred _ _ _ _ _ _ Run Small Hot) Before).
Qed.
End AguaLPendingHighMath.
