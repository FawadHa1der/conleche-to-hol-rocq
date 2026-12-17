(** The promoter can allocate a persistent name under the scratch
    cursor. The copy uses the preallocation frontier, so this proof
    also preserves any live low source, with no source-tier premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell
  AguaLPendingSliceBypass AguaCheckerSourceProgram AguaLPendingSlicePoolTier
  AguaLProtectedArray AguaLArenaWriteRecord AguaLArenaPoolCopy0
  AguaLArenaPoolCopy0Memory AguaLEnvPromoteCv AguaLPendingPromoteCopy
  AguaLPendingTempListFresh AguaLArenaPoolReadback AguaLPendingTempListAfterFrontier.
Import AguaLArenaPoolReadback.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell
  AguaLProtectedArray AguaLArenaWriteRecord AguaLArenaPoolCopy0 AguaLArenaPoolCopy0Memory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiKeep.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingPromoteCopy.
Module F := AguaLPendingTempListAfterFrontier.
Definition ordinary c :=
  arraySafeb 0 (fun _ => false) c &&
  arraySafeb 62 (fun _ => false) c &&
  controlSafeb (W 0) (fun _ => false) c.
Definition selected name := AguaLPendingSlicePoolTier.selected name &&
  negb (String.eqb name "pool_copy0" || String.eqb name "promote_l_pool").
Definition allowed name (args : list expr) :=
  selected name || (String.eqb name "pool_copy0" && Nat.eqb (List.length args) 2).
Fixpoint safe c :=
  match c with
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f args => allowed f args
  | _ => ordinary c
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
Definition Keep m t :=
  PoolSmall m -> PoolSmall t /\
    forall src n, C.SafeSlice m src n ->
      C.SafeSlice t src n /\ poolWords t src n = poolWords m src n.
Lemma same m : Keep m m.
Proof. intros Small. split;[exact Small|intros;split;[assumption|reflexivity]]. Qed.
Lemma trans m u t : Keep m u -> Keep u t -> Keep m t.
Proof.
  intros First Second Small. destruct (First Small) as [Mid Fst].
  destruct (Second Mid) as [End Snd]. split;[exact End|].
  intros src n Safe. destruct (Fst _ _ Safe) as [Next Before].
  destruct (Snd _ _ Next) as [Last After]. exact (conj Last (eq_trans After Before)).
Qed.
Lemma copied k src n s vs t :
  invoke P (exec P k) "pool_copy0" [src;n] s = Ok (vs,t) ->
  Keep (heap s) (heap t).
Proof.
  intros Run Small.
  pose proof (C.copied _ _ _ _ _ _ Small Run) as Protected.
  destruct (pool_copy0_literal_success _ _ _ _ _ _ _
    AguaLPendingSliceBypass.copyCode AguaLPendingSliceBypass.allocCode Run)
    as (_ & Facts & _ & End).
  pose proof (proj1 (F.allocated _ _ _ _ Small Facts)) as Next.
  pose proof (proj1 (proj2 (pool_alloc0_geometry _ _ _ _ Small Facts))) as Sum.
  assert (Cursor : alloc0Q (heap t) = alloc0Q (alloc0Mem (heap s) n)).
  { rewrite End. unfold alloc0Q at 1. unfold poolTop,poolSavedTop,readWord.
    rewrite !cp0W_other by discriminate. reflexivity. }
  split.
  - unfold PoolSmall. rewrite End,!cp0W_size. unfold alloc0Mem. rewrite !size_set64.
    exact Small.
  - intros o l Safe. split;[|exact (C.words_safe _ _ _ _ Protected Safe)].
    unfold C.SafeSlice in Safe |- *. rewrite Cursor,Next,Sum.
    destruct Safe as [Zero|[Low|High]].
    + left. exact Zero.
    + right. left. pose proof (U_range n). lia.
    + right. right. exact High.
Qed.
Lemma plain k c s sig t :
  ordinary c = true -> step P (exec P k) c s = Ok (sig,t) -> Keep (heap s) (heap t).
Proof.
  intros Good Run Small. unfold ordinary in Good.
  apply andb_true_iff in Good as [Both Top]. apply andb_true_iff in Both as [Pool Saved].
  pose proof (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty sig t
    Run (holds_empty s)))) as Sizes.
  rewrite <- exec_unroll in Run.
  assert (Active : poolTop (heap t) = poolTop (heap s)).
  { exact (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
      ltac:(intros name fd Impossible;discriminate) c s sig t Top Run). }
  assert (Prior : poolSavedTop (heap t) = poolSavedTop (heap s)).
  { unfold poolSavedTop,readWord.
    rewrite (exec_array_preserved 62 (fun _ => false) P (Datatypes.S k)
      ltac:(intros name fd Impossible;discriminate) c s sig t Saved Run (tier0 62) eq_refl).
    reflexivity. }
  split;[unfold PoolSmall;rewrite !Sizes;exact Small|].
  intros src n Safe. split.
  - unfold C.SafeSlice,alloc0Q. rewrite Active,Prior. exact Safe.
  - apply AguaLPendingTempListFresh.words_same. intro u.
    exact (exec_array_preserved 0 (fun _ => false) P (Datatypes.S k)
      ltac:(intros name fd Impossible;discriminate) c s sig t Pool Run (tierA 0 u) eq_refl).
Qed.
Definition Prefix k :=
  forall c s sig t, safe c = true -> exec P k c s = Ok (sig,t) ->
    Keep (heap s) (heap t).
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
      exact (trans _ _ _ (IHc s Normal mid A One) (IHd mid r t B Rest)).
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
        exact (trans _ _ _ (IHc _ _ _ Safe Body) (IH (While b c) mid r t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body).
    + injection Result as Signal Last. subst t. apply same.
  - cbn [step] in Run. destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t.
    rewrite setLocs_heap. unfold allowed in Safe. apply orb_true_iff in Safe as [Main|Alloc].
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
  Keep m t.
Proof.
  intro Run.
  pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call.
  unfold invoke in Call. destruct (lookup P "promote_l") as [fd|] eqn:Find;[|discriminate].
  destruct (bind_ok Call) as [[sig last] [Body Final]]. injection Final as Values End.
  change (heap last = t) in End. subst t.
  exact (sound k _ _ _ _ (found _ check _ _ Find eq_refl) Body).
Qed.
End AguaLPendingTempListPiKeep.
Print Assumptions AguaLPendingTempListPiKeep.level.
