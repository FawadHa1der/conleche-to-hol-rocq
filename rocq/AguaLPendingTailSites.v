(** The five remaining arithmetic procedures cannot decrease the pool
    cursor, even at nested call sites. The high-slice invariant now
    requires just the arguments supplied to the literal interner. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPromotionList AguaLPendingLqPath
  AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLIwReset AguaLInlineBody AguaLPendingDecode
  AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingWorkerGraphCode AguaLPendingPoolSites AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerLeaves AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolVisit
  AguaLPendingWorkerLimbSites AguaLPendingHighMath AguaLPendingHighLeaves
  AguaLPendingHighVisit AguaLPendingTailMul AguaLPendingTailDiv
  AguaLPendingTailShift AguaLPendingTailPow.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPromotionList AguaLPendingLqPath
  AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTailSites.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module C := AguaLPendingWorkerPoolCursor.
Module E := AguaLPendingWorkerPoolEntry.
Module L := AguaLPendingWorkerLimbSites.
Module A := AguaLPendingHighMath.
Module Y := AguaLPendingHighLeaves.
Module T := AguaLPendingTailPow.
Module Sites := AguaLPendingPoolSites.
Module Wk := AguaLPendingWorkerLeaves.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Lemma pool f : A.later f = true -> G.pool f = true.
Proof.
  intro Later. unfold A.later,L.remaining in Later.
  apply existsb_exists in Later as [g [Names Same]]. apply String.eqb_eq in Same. subst f.
  destruct Names as [E|[E|[E|[E|[E|[]]]]]];subst g;reflexivity.
Qed.
Local Ltac four vs Len :=
  change (List.length vs = 4%nat) in Len;
  destruct vs as [|a [|b [|c [|d [|e xs]]]]]; try discriminate Len.
Lemma grow k f vs m replies t :
  A.later f = true -> List.length vs = Sites.arity f ->
  run P k f vs m = Ok (replies,t) -> Upper m -> High m -> T.Advance m t.
Proof.
  intros Later Len Run Small Hot. unfold A.later,L.remaining in Later.
  apply existsb_exists in Later as [g [Names Same]]. apply String.eqb_eq in Same. subst f.
  destruct Names as [E|[E|[E|[E|[E|[]]]]]];subst g.
  - four vs Len. exact (AguaLPendingTailDiv.divmod _ _ _ _ _ _ _ _ Run Small Hot).
  - four vs Len. exact (T.grows _ _ _ (AguaLPendingTailMul.mul _ _ _ _ _ _ _ _ Run Small Hot)).
  - change (List.length vs = 3%nat) in Len.
    destruct vs as [|a [|b [|c [|d xs]]]]; try discriminate Len.
    exact (proj1 (T.pow _ _ _ _ _ _ _ Run Small Hot)).
  - four vs Len. exact (T.grows _ _ _ (AguaLPendingTailShift.shl _ _ _ _ _ _ _ _ Run Small Hot)).
  - four vs Len. exact (T.grows _ _ _ (AguaLPendingTailShift.shr _ _ _ _ _ _ _ _ Run Small Hot)).
Qed.

Theorem monotone root fuel args initial :
  E.node root -> E.Entry initial -> Y.Monotone root fuel args initial.
Proof.
  intros Root Entry owner k outputs f actual s vs replies t Later Path Args Run.
  pose proof (pool _ Later) as Pool.
  pose proof (C.path _ _ _ _ _ _ _ _ Root Entry Path) as At.
  inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [C.quiet] in Quiet. rewrite Pool in Quiet. cbn [negb] in Quiet.
    rewrite andb_false_r in Quiet. discriminate.
  - cbn [Wk.accepts] in Safe. rewrite (C.allowed _ Pool) in Safe.
    change (Wk.leaf Sites.rules f && Wk.admits Sites.rules f actual = true) in Safe.
    apply andb_true_iff in Safe as [_ Arity].
    change (Nat.eqb (List.length actual) (Sites.arity f) = true) in Arity.
    apply Nat.eqb_eq in Arity. rewrite <- (@AguaLInlineBody.eval_args_length actual s vs Args) in Arity.
    rewrite invoke_from_run in Run.
    destruct (run P k f vs (heap s)) as [[ws out]|err] eqn:Call; [|discriminate].
    injection Run as Same Final. subst t.
    exact (grow _ _ _ _ _ _ Later Arity Call (proj1 Start) (proj2 Start)).
Qed.

Import AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder.
Theorem both m count last j pc v g k s t f :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Y.Offsets "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Y.Offsets "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  L.Bounds "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) /\
  L.Bounds "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f).
Proof.
  intros Start Event Flow Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  refine (AguaLPendingHighVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow
    (conj Infer _) (conj Whnf _)).
  - exact (monotone _ _ _ _ (proj1 E.roots) Initial).
  - exact (monotone _ _ _ _ (proj2 E.roots) Second).
Qed.
End AguaLPendingTailSites.

Print Assumptions
  AguaLPendingTailMul.mul
  AguaLPendingTailShift.shl
  AguaLPendingTailShift.shr
  AguaLPendingTailPow.pow
  AguaLPendingTailDiv.divmod
  AguaLPendingTailSites.grow
  AguaLPendingTailSites.monotone
  AguaLPendingTailSites.both.
