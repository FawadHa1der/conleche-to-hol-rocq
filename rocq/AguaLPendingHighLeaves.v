(** Combine the concrete call effects. The remaining premises concern the
    literal offset and length at reached intern_lit calls and movement of
    the cursor in five arithmetic procedures. Neither refers to the old
    contents of a scratch record or to payload preservation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingScratchPool AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLInlineBody AguaLPendingPinFootprint
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerGraphCode AguaLPendingPoolSites
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolEntry
  AguaLPendingHighIntern AguaLPendingHighShort AguaLPendingHighMath AguaLPendingHighFlow.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingScratchPool AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighLeaves.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module H := AguaLPendingWorkerPoolPayload.
Module E := AguaLPendingWorkerPoolEntry.
Module C := AguaLPendingWorkerPoolCursor.
Module J := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module I := AguaLPendingHighIntern.
Module A := AguaLPendingHighMath.
Module D := AguaLPendingHighFlow.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Offsets :=
  forall owner k outputs args s o n replies t,
    site owner (Datatypes.S k) (Call outputs "intern_lit" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_lit" [o;n] s = Ok (replies,t) ->
    Inside (heap s) o n.

Definition Monotone :=
  forall owner k outputs f args s values replies t,
    A.later f = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    U (poolTop (heap s)) <= U (poolTop (heap t)).

Theorem leaves :
  E.node root -> E.Entry initial -> Offsets -> Monotone ->
  D.Leaves root fuel actual initial.
Proof.
  intros Root Entry Offset More owner k outputs f args s values replies t Good Path Args Run Before.
  unfold D.valid in Good. apply orb_true_iff in Good as [Intern|Primitive].
  - apply andb_true_iff in Intern as [Accepted NotList].
    destruct (J.cover f Accepted) as [c [Valid Name]]. subst f.
    destruct (F.cases c CLevels) as [List|Other]; [subst c;discriminate NotList|].
    destruct (F.cases c CLit) as [Lit|Another].
    + subst c. pose proof (J.size CLit _ _ _ _ _ _ _ _ _ _ Path Args) as Len.
      change (List.length values = 2%nat) in Len.
      destruct values as [|o [|n [|z rest]]]; try discriminate Len.
      exact (I.invoke_pair CLit k o n s replies t (or_intror eq_refl)
        Run (Offset owner k outputs args s o n replies t Path Args Run) Before).
    + exact (keep _ _ (I.invoke_other c _ _ _ _ _ Valid Other Another Run) Before).
  - apply andb_true_iff in Primitive as [Pool Len].
    apply Nat.eqb_eq in Len.
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Len.
    destruct (E.path _ _ _ _ _ _ _ _ Root Entry Path) as [_ [_ [_ [Ready _]]]].
    destruct (C.call _ _ _ _ _ _ _ _ _ _ _ _ _ Root Entry Pool Path Args Run) as [Hot _].
    pose proof (fun Later => More owner k outputs f args s values replies t Later Path Args Run)
      as Grows.
    rewrite invoke_from_run in Run.
    destruct (run P k f values (heap s)) as [[vs out]|err] eqn:Call; [|discriminate].
    injection Run as Same Final. subst t.
    destruct (H.classify _ Pool) as [Short|Arith].
    + exact (AguaLPendingHighShort.effect _ _ _ _ _ _ Short Len Call (proj1 Ready) Hot Before).
    + exact (A.bounded _ _ _ _ _ _ Arith Len Call (proj1 Ready) Hot Grows Before).
Qed.
End Root.
End AguaLPendingHighLeaves.
