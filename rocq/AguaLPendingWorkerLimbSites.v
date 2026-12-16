(** Reduce the live arithmetic write obligation from twelve entry
    points to five. Recover arity, high-tier mode and capacity through
    the actual worker reach path, also for nested arithmetic calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingWorkerGraphCode AguaCheckerSourceProgram AguaLInlineBody
  AguaLPendingWorkerLeaves AguaLPendingPoolSites AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolAccess
  AguaLPendingWorkerInterns AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerLimbLoop AguaLPendingWorkerLimb AguaLPendingWorkerUnary.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbSites.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Definition remaining f := existsb (String.eqb f)
  ["nat_divmod";"nat_mul";"nat_pow";"nat_shl";"nat_shr"].
Local Ltac args4 args Len :=
  change (List.length args = 4%nat) in Len;
  destruct args as [|a [|b [|c [|d [|e xs]]]]]; try discriminate Len.
Local Ltac args2 args Len :=
  change (List.length args = 2%nat) in Len;
  destruct args as [|a [|b [|c xs]]]; try discriminate Len.

Lemma effect k f values m replies t :
  AguaLPendingPoolSites.arithmetic f = true -> remaining f = false ->
  List.length values = AguaLPendingPoolSites.arity f ->
  run P k f values m = Ok (replies,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Allowed Known Len Run Small Hot.
  unfold AguaLPendingPoolSites.arithmetic in Allowed. rewrite !orb_true_iff in Allowed.
  destruct Allowed as [[[Bin|Pow]|Pred]|Succ].
  - unfold AguaLPendingPoolSites.binary in Bin.
    apply existsb_exists in Bin as [name [Names Equal]]. apply String.eqb_eq in Equal. subst f.
    destruct Names as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]];
      subst name; try discriminate Known; args4 values Len.
    + exact (proj1 (AguaLPendingWorkerLimb.binary _ _ _ _ _ _ _ _ _ _
        AguaLPendingWorkerLimb.addition Run Small Hot)).
    + exact (proj1 (AguaLPendingWorkerLimb.binary _ _ _ _ _ _ _ _ _ _
        AguaLPendingWorkerLimb.subtraction Run Small Hot)).
    + exact (proj1 (AguaLPendingWorkerLimb.binary _ _ _ _ _ _ _ _ _ _
        AguaLPendingWorkerLimb.conjunction Run Small Hot)).
    + exact (proj1 (AguaLPendingWorkerLimb.binary _ _ _ _ _ _ _ _ _ _
        AguaLPendingWorkerLimb.disjunction Run Small Hot)).
    + exact (proj1 (AguaLPendingWorkerLimb.binary _ _ _ _ _ _ _ _ _ _
        AguaLPendingWorkerLimb.exclusive Run Small Hot)).
  - apply String.eqb_eq in Pow. subst f. discriminate Known.
  - apply String.eqb_eq in Pred. subst f. args2 values Len.
    exact (proj1 (AguaLPendingWorkerUnary.prefix _ _ _ _ _
      (AguaLPendingWorkerUnary.pred _ _ _ _ _ _ Run Small Hot))).
  - apply String.eqb_eq in Succ. subst f. args2 values Len.
    exact (proj1 (AguaLPendingWorkerUnary.prefix _ _ _ _ _
      (AguaLPendingWorkerUnary.succ _ _ _ _ _ _ Run Small Hot))).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Bounds :=
  forall owner k outputs f args s values replies t,
    pool f = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    AguaLPendingWorkerPoolPayload.Bounded (heap s).
Definition Remainder :=
  AguaLPendingWorkerPoolPayload.Calls root fuel actual initial
    (fun f => remaining f = true) AguaLPendingWorkerPoolAccess.Payloads.

Lemma known : AguaLPendingWorkerPoolEntry.node root ->
  AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerPoolPayload.Calls root fuel actual initial
    (fun f => AguaLPendingPoolSites.arithmetic f = true /\ remaining f = false)
    (fun m t => PoolPrefixAgree m t (poolTop m)).
Proof.
  intros Root Entry owner k outputs f args s values replies t Pool [Arith Done] Path Args Run.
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
    exact (effect _ _ _ _ _ _ Arith Done Arity Call (proj1 Start) (proj2 Start)).
Qed.

Theorem arithmetic : AguaLPendingWorkerPoolEntry.node root ->
  AguaLPendingWorkerPoolEntry.Entry initial -> Bounds -> Remainder ->
  AguaLPendingWorkerPoolPayload.Arithmetic root fuel actual initial.
Proof.
  intros Root Entry Bound Rest owner k outputs f args s values replies t Pool Arith Path Args Run.
  destruct (remaining f) eqn:Done.
  - exact (Rest _ _ _ _ _ _ _ _ _ Pool Done Path Args Run).
  - exact (AguaLPendingWorkerPoolPayload.preserved _ _
      (known Root Entry _ _ _ _ _ _ _ _ _ Pool (conj Arith Done) Path Args Run)
      (Bound _ _ _ _ _ _ _ _ _ Pool Path Args Run)).
Qed.

Theorem required base :
  AguaLPendingWorkerPoolEntry.node root -> AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerInterns.Children root fuel actual initial ->
  Bounds -> Remainder -> AguaLPendingWorkerGraphEffects.Misses root fuel actual initial base ->
  AguaLPendingWorkerGraphEffects.Required root fuel actual initial base.
Proof.
  intros Root Entry Child Bound Rest Miss.
  refine (AguaLPendingWorkerPoolPayload.required _ _ _ _ _ Root Entry Child _
    (arithmetic Root Entry Bound Rest) Miss).
  intros owner k outputs f args s values replies t Pool _ Path Args Run.
  exact (Bound _ _ _ _ _ _ _ _ _ Pool Path Args Run).
Qed.
End Root.
End AguaLPendingWorkerLimbSites.
Print Assumptions
  AguaLPendingWorkerLimbLoop.iterations
  AguaLPendingWorkerLimb.binary
  AguaLPendingWorkerUnary.succ
  AguaLPendingWorkerUnary.pred
  AguaLPendingWorkerUnary.prefix
  AguaLPendingWorkerLimbSites.effect
  AguaLPendingWorkerLimbSites.known
  AguaLPendingWorkerLimbSites.arithmetic
  AguaLPendingWorkerLimbSites.required.
