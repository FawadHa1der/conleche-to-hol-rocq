(** Recursive promote_l may copy names into the persistent pool.
    Even in that case all scratch words survive. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell
  AguaLPendingSliceBypass AguaCheckerSourceProgram AguaLPendingSlicePoolTier
  AguaLProtectedArray AguaLArenaWriteRecord AguaLArenaPoolCopy0
  AguaLArenaPoolCopy0Memory AguaLEnvPromoteCv.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell
  AguaLProtectedArray AguaLArenaWriteRecord AguaLArenaPoolCopy0 AguaLArenaPoolCopy0Memory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiFrame.
Local Notation P := AguaCheckerSourceProgram.
Definition selected name := AguaLPendingSlicePoolTier.selected name &&
  negb (String.eqb name "pool_copy0" || String.eqb name "promote_l_pool").
Definition allowed name (args : list expr) :=
  selected name || (String.eqb name "pool_copy0" && Nat.eqb (List.length args) 2).
Fixpoint safe c :=
  match c with
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f args => allowed f args
  | _ => arraySafeb 0 (fun _ => false) c
  end.
Definition checked (p : program) :=
  forallb (fun e => negb (selected (fst e)) || safe (body (snd e))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall f fd,
  lookup p f = Some fd -> selected f = true -> safe (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find Pick;[discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Find as Eq. subst fd.
    rewrite Pick in Head. exact Head.
  - exact (IH Tail _ _ Find Pick).
Qed.
Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb set64.
Definition scratch s := words (heap s) (Tiered 0 true).
Lemma copied k src n s vs t :
  invoke P (exec P k) "pool_copy0" [src;n] s = Ok (vs,t) ->
  scratch t = scratch s.
Proof.
  intro Run. destruct (pool_copy0_literal_success _ _ _ _ _ _ _
    AguaLPendingSliceBypass.copyCode AguaLPendingSliceBypass.allocCode Run)
    as (_ & _ & _ & Result).
  unfold scratch. rewrite Result,cp0W_other by discriminate.
  unfold alloc0Mem,alloc0Header. destruct (alloc0Low _);
    apply words_set64_other;discriminate.
Qed.
Lemma plain k c s sig t :
  arraySafeb 0 (fun _ => false) c = true ->
  step P (exec P k) c s = Ok (sig,t) -> scratch t = scratch s.
Proof.
  intros Good Run. rewrite <- exec_unroll in Run.
  exact (exec_array_preserved 0 (fun _ => false) P (Datatypes.S k)
    ltac:(intros name fd Impossible;discriminate) c s sig t Good Run (Tiered 0 true) eq_refl).
Qed.
Definition Prefix k :=
  forall c s sig t, safe c = true -> exec P k c s = Ok (sig,t) ->
    scratch t = scratch s.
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
      exact (eq_trans (IHd mid r t B Rest)
        (IHc s Normal mid A One)).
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
        exact (eq_trans (IH (While b c) mid r t Safe Rest) (IHc _ _ _ Safe Body)).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body).
    + injection Result as Signal Last. subst t. reflexivity.
  - cbn [step] in Run. destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t.
    assert (Eq : scratch (setLocs mid xs replies) = scratch mid).
    { unfold scratch. rewrite setLocs_heap. reflexivity. }
    rewrite Eq. unfold allowed in Safe. apply orb_true_iff in Safe as [Main|Alloc].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Find; [|discriminate].
      destruct (bind_ok Call) as [[sig last] [Body Final]]. injection Final as Vs Done. subst mid.
      exact (IH (body fd) _ _ _ (found _ check _ _ Find Main) Body).
    + apply andb_true_iff in Alloc as [Name Count]. apply String.eqb_eq in Name. subst f.
      rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
      destruct values as [|src [|n [|extra rest]]];try discriminate Count.
      exact (copied k src n s replies mid Call).
Qed.
Lemma sound k : Prefix k.
Proof. induction k as [|k IH];[intros c s sig t _ Run;discriminate|exact (next k IH)]. Qed.
Theorem level k depth h m vs t :
  run P k "promote_l" [depth;h] m = Ok (vs,t) ->
  words t (Tiered 0 true) = words m (Tiered 0 true).
Proof.
  intro Run.
  pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call.
  unfold invoke in Call. destruct (lookup P "promote_l") as [fd|] eqn:Find;[|discriminate].
  destruct (bind_ok Call) as [[sig last] [Body Final]]. injection Final as Values End.
  change (heap last = t) in End. subst t.
  exact (sound k _ _ _ _ (found _ check _ _ Find eq_refl) Body).
Qed.
End AguaLPendingTempListAfterPiFrame.
Print Assumptions AguaLPendingTempListAfterPiFrame.check
  AguaLPendingTempListAfterPiFrame.level.
