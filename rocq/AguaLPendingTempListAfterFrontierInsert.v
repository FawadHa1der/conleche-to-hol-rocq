(** An interner preserves both cursor locations. Old rows therefore
    retain their bounds. A new bound is required only for an actual
    nonempty persistent levels miss still present at the handoff. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLAbiLayout AguaLProtectedControlCell AguaLProtectedArray AguaLInlineBody
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaSchema
  AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingTempListAfterCells AguaLPendingTempListAfterTrace
  AguaLPendingTempListAfterFrontier AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLAbiLayout AguaLProtectedControlCell AguaLProtectedArray
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaSchema
  AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingTempListAfterFrontier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierInsert.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.
Local Notation isolated := AguaLPendingTempListAfterTrace.isolated.
Lemma arrays : ArrayClosed 62 isolated P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma cells : ControlClosed (W 0) isolated P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM U W.
Lemma unchanged k f xs s rs t : isolated f = true ->
  invoke P (exec P k) f xs s = Ok (rs,t) ->
  poolTop (heap t) = poolTop (heap s) /\ alloc0Q (heap t) = alloc0Q (heap s).
Proof.
  intros Closed Run.
  assert (Top : poolTop (heap t) = poolTop (heap s)).
  { exact (call_control_preserved _ _ _ k _ _ _ _ _ cells Closed Run). }
  split;[exact Top|]. unfold alloc0Q. rewrite Top. unfold poolSavedTop,readWord.
  rewrite (call_array_preserved _ _ _ k _ _ _ _ _ arrays Closed Run (tier0 62) eq_refl).
  reflexivity.
Qed.
Definition Publishes input pins final :=
  forall owner k outputs args s replies t i o n,
    allowed owner "intern_ls" = true ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
    Inserted k Ls (heap s) "ls_push" [] i o n ->
    Pick final Ls i o n -> Inside o n -> n <> W 0 ->
    U o + U n <= U (alloc0Q (heap s)).
Theorem special input pins final k owner outputs f args s values replies t :
  Publishes input pins final ->
  action owner f args = true -> ordinary f = false ->
  site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid final (heap s) -> Valid final (heap t).
Proof.
  intros Insert Safe NotOrdinary Path Args Run [Tag Live].
  unfold action in Safe. rewrite NotOrdinary in Safe. cbn [orb] in Safe.
  apply andb_true_iff in Safe as [Allowed Kind].
  assert (Closed : isolated f = true).
  { apply orb_true_iff in Kind as [Pairs|Names].
    - apply andb_true_iff in Pairs as [Kind _]. apply orb_true_iff in Kind as [Lits|Lists].
      + apply orb_true_iff in Lits as [Plain|Str];[apply String.eqb_eq in Plain|apply String.eqb_eq in Str];
          subst f;reflexivity.
      + apply String.eqb_eq in Lists. subst f. reflexivity.
    - apply andb_true_iff in Names as [Kind _]. apply String.eqb_eq in Kind. subst f. reflexivity. }
  destruct (unchanged _ _ _ _ _ _ Closed Run) as [Top Old].
  split;[unfold AguaLPendingTempListAfterFrontier.Tier;rewrite Top;exact Tag|].
  assert (Same : Mark final (heap t) = Mark final (heap s)).
  { unfold Mark. rewrite Old. reflexivity. }
  rewrite Same.
  rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Kind.
  apply orb_true_iff in Kind as [Pairs|Names].
  - apply andb_true_iff in Pairs as [Kind Size].
    destruct values as [|o [|n [|extra rest]]]; try discriminate Size.
    apply orb_true_iff in Kind as [Lits|Lists].
    + apply orb_true_iff in Lits as [Plain|Str].
      * apply String.eqb_eq in Plain. subst f.
        refine (AguaLPendingSliceIntern.pair (Mark final (heap s)) Lit _ _ _ _ _ k o n s replies t
          internL eq_refl writerL Run _ Live).
        intros i _ Bad. discriminate Bad.
      * apply String.eqb_eq in Str. subst f.
        refine (AguaLPendingSliceIntern.pair (Mark final (heap s)) Lit _ _ _ _ _ k o n s replies t
          internS eq_refl writerS Run _ Live).
        intros i _ Bad. discriminate Bad.
    + apply String.eqb_eq in Lists. subst f.
      refine (AguaLPendingSliceIntern.pair (Mark final (heap s)) Ls _ _ _ _ _ k o n s replies t
        internU eq_refl writerU Run _ Live).
      intros i New _ End Room Nonempty.
      exact (Insert _ _ _ _ _ _ _ _ _ _ Allowed Path Args Run New End Room Nonempty).
  - apply andb_true_iff in Names as [Kind Size].
    destruct values as [|parent [|o [|n [|extra rest]]]]; try discriminate Size.
    apply String.eqb_eq in Kind. subst f.
    refine (AguaLPendingSliceIntern.named (Mark final (heap s)) k parent o n s replies t Run _
      Live).
    intros i _ Bad. discriminate Bad.
Qed.
End AguaLPendingTempListAfterFrontierInsert.
Print Assumptions AguaLPendingTempListAfterFrontierInsert.unchanged
  AguaLPendingTempListAfterFrontierInsert.special.
