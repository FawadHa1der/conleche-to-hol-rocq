(** Promotion can advance the saved persistent cursor but cannot advance a high cursor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell
  AguaLPendingSliceBypass AguaLPendingSlicePoolTier AguaCheckerSourceProgram.
Import AguaLPendingSlicePoolTier.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiPromote.
Local Notation P := AguaCheckerSourceProgram.
Lemma distinct : X64Words.eqb (W 1) (W 0) = false.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb set64.
Definition Same s t := tag s = W 1 -> poolTop (heap t) = poolTop (heap s).
Lemma chain s u t : Same s u -> Same u t -> Same s t.
Proof.
  intros A B High. rewrite B;[exact (A High)|].
  unfold tag. rewrite (A High). exact High.
Qed.
Lemma alloc k n s vs t :
  invoke P (exec P k) "pool_alloc0" [n] s = Ok (vs,t) -> Same s t.
Proof.
  intros Run High.
  assert (Code : lookup P "pool_alloc0" = Some exactPoolAlloc0).
  { rewrite pool_alloc0_literal. exact AguaLPendingSliceBypass.allocCode. }
  destruct (pool_alloc0_success _ _ _ _ _ _ _ Code Run) as [_ Facts].
  unfold tag in High. rewrite (alloc0_memory _ _ _ _ Facts).
  unfold alloc0Mem,alloc0Header,alloc0Low. rewrite High,distinct.
  unfold poolTop. rewrite read_word_set64_other by discriminate. reflexivity.
Qed.
Lemma plain k c s sig t :
  controlSafeb (W 0) (fun _ => false) c = true ->
  step P (exec P k) c s = Ok (sig,t) -> Same s t.
Proof.
  intros Good Run _. rewrite <- exec_unroll in Run.
  exact (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
    ltac:(intros name fd Impossible;discriminate) c s sig t Good Run).
Qed.
Definition Prefix k := forall c s sig t,
  safe c = true -> exec P k c s = Ok (sig,t) -> Same s t.
Lemma next k : Prefix k -> Prefix (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros s r t Safe Run;
    rewrite exec_unroll in Run; cbn [safe] in Safe;
    try match type of Run with
      | step _ _ ?code _ = _ => exact (plain k code s r t Safe Run)
    end.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]]. destruct flag.
    + change (step P (exec P k) d mid = Ok (r,t)) in Rest.
      exact (chain _ _ _ (IHc s Normal mid A One) (IHd mid r t B Rest)).
    + injection Rest as Signal Last. subst t. exact (IHc _ _ _ A One).
    + injection Rest as Signal Last. subst t. exact (IHc _ _ _ A One).
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Test Result]]. destruct value.
    + exact (IHc _ _ _ A Result).
    + exact (IHd _ _ _ B Result).
  - cbn [step] in Run.
    destruct (bind_ok Run) as [value [Test Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]]. destruct flag.
      * change (exec P k (While b c) mid = Ok (r,t)) in Rest.
        exact (chain _ _ _ (IHc _ _ _ Safe Body) (IH (While b c) mid r t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body).
    + injection Result as Signal Last. subst t. intro. reflexivity.
  - cbn [step] in Run. destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t.
    assert (Eq : Same s (setLocs mid xs replies) = Same s mid).
    { unfold Same. rewrite setLocs_heap. reflexivity. }
    rewrite Eq. unfold allowed in Safe. apply orb_true_iff in Safe as [Main|Alloc].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Find; [|discriminate].
      destruct (bind_ok Call) as [[sig last] [Body Final]]. injection Final as Vs Done. subst mid.
      exact (IH (body fd) _ _ _ (found _ check _ _ Find Main) Body).
    + apply andb_true_iff in Alloc as [Name Count]. apply String.eqb_eq in Name. subst f.
      rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
      destruct values as [|n [|extra rest]];try discriminate Count.
      exact (alloc k n s replies mid Call).
Qed.
Lemma sound k : Prefix k.
Proof. induction k as [|k IH];[intros c s sig t _ Run;discriminate|exact (next k IH)]. Qed.
Theorem promote k outputs args s t :
  step P (exec P k) (Call outputs "promote_l_pool" args) s = Ok (Normal,t) ->
  Same s t.
Proof.
  intro Run.
  exact (sound (Datatypes.S k) (Call outputs "promote_l_pool" args) s Normal t
    eq_refl Run).
Qed.
End AguaLPendingTempListPiPromote.
Print Assumptions AguaLPendingTempListPiPromote.promote.
