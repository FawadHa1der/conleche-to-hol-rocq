(** All arithmetic leaves now preserve the payloads of the old live
    high rows when those rows are below the current cursor. No caller
    needs to supply arithmetic effects at any reached invocation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingWorkerGraphCode AguaCheckerSourceProgram AguaLInlineBody
  AguaLPendingWorkerLeaves AguaLPendingPoolSites AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolAccess
  AguaLPendingWorkerInterns AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerLimbSites
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbMac AguaLPendingWorkerLimbMul
  AguaLPendingWorkerLimbSweep AguaLPendingWorkerLimbShift AguaLPendingWorkerLimbPow
  AguaLPendingWorkerDivBits AguaLPendingWorkerDivWindow AguaLPendingWorkerDivQuotient
  AguaLPendingWorkerDivmod.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerArithmetic.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Local Ltac args4 args Len :=
  change (List.length args = 4%nat) in Len;
  destruct args as [|a [|b [|c [|d [|e xs]]]]]; try discriminate Len.
Lemma effect k f values m replies t :
  AguaLPendingWorkerLimbSites.remaining f = true ->
  List.length values = AguaLPendingPoolSites.arity f ->
  run P k f values m = Ok (replies,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Allowed Len Run. unfold AguaLPendingWorkerLimbSites.remaining in Allowed.
  apply existsb_exists in Allowed as [name [Names Equal]]. apply String.eqb_eq in Equal. subst f.
  destruct Names as [H|[H|[H|[H|[H|[]]]]]]; subst name.
  - args4 values Len. exact (AguaLPendingWorkerDivmod.divmod _ _ _ _ _ _ _ _ Run).
  - args4 values Len. exact (AguaLPendingWorkerLimbMul.mul _ _ _ _ _ _ _ _ Run).
  - change (List.length values = 3%nat) in Len.
    destruct values as [|a [|b [|c [|d xs]]]]; try discriminate Len.
    exact (AguaLPendingWorkerLimbPow.pow _ _ _ _ _ _ _ Run).
  - args4 values Len. exact (AguaLPendingWorkerLimbShift.shl _ _ _ _ _ _ _ _ Run).
  - args4 values Len. exact (AguaLPendingWorkerLimbShift.shr _ _ _ _ _ _ _ _ Run).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Lemma prefix : AguaLPendingWorkerPoolEntry.node root ->
  AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerPoolPayload.Calls root fuel actual initial
    (fun f => AguaLPendingWorkerLimbSites.remaining f = true)
    (fun m t => PoolPrefixAgree m t (poolTop m)).
Proof.
  intros Root Entry owner k outputs f args s values replies t Pool Done Path Args Run.
  pose proof (AguaLPendingWorkerPoolCursor.path _ _ _ _ _ _ _ _ Root Entry Path) as At.
  inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [AguaLPendingWorkerPoolCursor.quiet] in Quiet. rewrite Pool in Quiet.
    cbn [negb] in Quiet. rewrite andb_false_r in Quiet. discriminate.
  - cbn [AguaLPendingWorkerLeaves.accepts] in Safe.
    rewrite (AguaLPendingWorkerPoolCursor.allowed f Pool) in Safe.
    change (AguaLPendingWorkerLeaves.leaf AguaLPendingPoolSites.rules f &&
      AguaLPendingWorkerLeaves.admits AguaLPendingPoolSites.rules f args = true) in Safe.
    apply andb_true_iff in Safe as [_ Arity].
    change (Nat.eqb (List.length args) (AguaLPendingPoolSites.arity f) = true) in Arity.
    apply Nat.eqb_eq in Arity. rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Arity.
    rewrite invoke_from_run in Run.
    destruct (run P k f values (heap s)) as [[vs out]|err] eqn:Call; [|discriminate].
    injection Run as Same Final. subst t.
    exact (effect _ _ _ _ _ _ Done Arity Call (proj1 Start) (proj2 Start)).
Qed.

Theorem remainder : AguaLPendingWorkerPoolEntry.node root ->
  AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerLimbSites.Bounds root fuel actual initial ->
  AguaLPendingWorkerLimbSites.Remainder root fuel actual initial.
Proof.
  intros Root Entry Bound owner k outputs f args s values replies t Pool Name Path Args Run.
  exact (AguaLPendingWorkerPoolPayload.preserved _ _
    (prefix Root Entry _ _ _ _ _ _ _ _ _ Pool Name Path Args Run)
    (Bound _ _ _ _ _ _ _ _ _ Pool Path Args Run)).
Qed.

Theorem arithmetic : AguaLPendingWorkerPoolEntry.node root ->
  AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerLimbSites.Bounds root fuel actual initial ->
  AguaLPendingWorkerPoolPayload.Arithmetic root fuel actual initial.
Proof.
  intros Root Entry Bound.
  exact (AguaLPendingWorkerLimbSites.arithmetic _ _ _ _ Root Entry Bound
    (remainder Root Entry Bound)).
Qed.
Theorem required base :
  AguaLPendingWorkerPoolEntry.node root -> AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerInterns.Children root fuel actual initial ->
  AguaLPendingWorkerLimbSites.Bounds root fuel actual initial ->
  AguaLPendingWorkerGraphEffects.Misses root fuel actual initial base ->
  AguaLPendingWorkerGraphEffects.Required root fuel actual initial base.
Proof.
  intros Root Entry Child Bound Miss.
  exact (AguaLPendingWorkerLimbSites.required _ _ _ _ _ Root Entry Child Bound
    (remainder Root Entry Bound) Miss).
Qed.
End Root.
End AguaLPendingWorkerArithmetic.
Print Assumptions
  AguaLPendingWorkerLimbFill.fill
  AguaLPendingWorkerLimbMac.columns
  AguaLPendingWorkerLimbMul.mul
  AguaLPendingWorkerLimbPow.pow
  AguaLPendingWorkerLimbSweep.sweep
  AguaLPendingWorkerLimbShift.shl
  AguaLPendingWorkerLimbShift.shr
  AguaLPendingWorkerDivBits.bit
  AguaLPendingWorkerDivWindow.inner
  AguaLPendingWorkerDivQuotient.outer
  AguaLPendingWorkerDivmod.divmod
  AguaLPendingWorkerArithmetic.effect
  AguaLPendingWorkerArithmetic.prefix
  AguaLPendingWorkerArithmetic.remainder
  AguaLPendingWorkerArithmetic.arithmetic
  AguaLPendingWorkerArithmetic.required.
