(** Check every possible writer of the pending counter during phase A.
    The dispatch function and the phase B loader are excluded, including
    as recursive callees. The dedicated push routine is checked separately
    because it intentionally changes the protected word. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLHeapUpdateDomains AguaLPendingCell AguaLPendingPush.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLHeapUpdateDomains AguaLPendingCell.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingProgram.

Definition allowed name := negb (String.eqb name "check" || String.eqb name "check_b").
Definition other a := negb (Nat.eqb a 1).
Definition destination d := match d with Plain a | Tier a _ => other a end.
Fixpoint safe c := match c with
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ name _ => allowed name
  | St64 a i _ => other a || safeIndex i
  | St64T a _ _ _ | St32T a _ _ _ => other a
  | Copy64 d _ _ _ _ | Copy8W d _ _ _ _ => destination d
  | _ => true
  end.

Definition programSafe (p:program) := forallb (fun entry =>
  negb (allowed (fst entry)) || String.eqb (fst entry) "pend_push" ||
  safe (body (snd entry))) p.
Definition PushLookup p := lookup p "pend_push" = Some AguaLPendingPush.pushFunction.

Lemma checked_lookup p name fd :
  programSafe p = true -> allowed name = true ->
  lookup p name = Some fd -> name = "pend_push" \/ safe (body fd) = true.
Proof.
  induction p as [|[f g] p IH]; [discriminate|].
  cbn [programSafe forallb fst snd lookup]. rewrite andb_true_iff.
  intros [Head Tail] Allowed Lookup.
  destruct (String.eqb name f) eqn:Same; [|exact (IH Tail Allowed Lookup)].
  apply String.eqb_eq in Same. subst f. injection Lookup as Eq. subst g.
  rewrite Allowed in Head. cbn [negb orb] in Head.
  apply orb_true_iff in Head as [Push|Safe].
  - left. exact (proj1 (String.eqb_eq _ _) Push).
  - right. exact Safe.
Qed.

Lemma destination_other d s a :
  destination d = true -> evalWarr d s = Ok a -> arr a <> 1%nat.
Proof.
  destruct d as [n|n e]; cbn [destination evalWarr];
    unfold other; rewrite negb_true_iff, Nat.eqb_neq; intros Diff Run.
  - injection Run as Eq. subst a. exact Diff.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Eq. subst a. exact Diff.
Qed.

Lemma update_other m m' a :
  WordHeapUpdate m m' a -> arr a <> 1%nat ->
  PendingBound m -> PendingBound m'.
Proof.
  intros Update Other Bound n Read. apply Bound. unfold ld64 in Read |- *.
  assert (Different : tier0 1 <> a) by (intro Same; subst a; apply Other; reflexivity).
  rewrite (word_update_other Update Different) in Read. exact Read.
Qed.

Definition SafeExec (k : stmt -> state -> result (signal * state)) :=
  forall c s r t, safe c = true -> k c s = Ok (r,t) ->
    PendingBound (heap s) -> PendingBound (heap t).

Lemma call p fuel name args s values t :
  programSafe p = true -> PushLookup p -> SafeExec (exec p fuel) ->
  allowed name = true ->
  invoke p (exec p fuel) name args s = Ok (values,t) ->
  PendingBound (heap s) -> PendingBound (heap t).
Proof.
  intros Program Push Sound Allowed Run Bound. unfold invoke in Run.
  destruct (lookup p name) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Result]]. inversion Result; subst values t.
  destruct (checked_lookup _ _ _ Program Allowed Lookup) as [Same|Safe].
  - subst name. unfold PushLookup in Push. rewrite Push in Lookup.
    injection Lookup as Eq. subst fd.
    exact (AguaLPendingPush.push p fuel args _ r u Body Bound).
  - exact (Sound _ _ _ _ Safe Body Bound).
Qed.

Theorem single_step p fuel :
  programSafe p = true -> PushLookup p -> SafeExec (exec p fuel) ->
  SafeExec (step p (exec p fuel)).
Proof.
  intros Program Push Sound c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    intros s r t Safe Run Bound; cbn [safe] in Safe; cbn [step] in Run.
  - inversion Run; subst. exact Bound.
  - destruct (bind_ok Run) as [v [_ Result]]. inversion Result; subst. exact Bound.
  - destruct (bind_ok Run) as [j [_ Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (bytes (heap s) a)); [|discriminate].
    inversion Result; subst. exact Bound.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate].
    inversion Result; subst. cbn [heap setHeap]. apply store; [|exact Bound].
    apply orb_true_iff in Safe as [Different|IndexSafe].
    + left. unfold other in Different. apply negb_true_iff, Nat.eqb_neq in Different. exact Different.
    + right. exact (safe_index _ _ _ IndexSafe Index).
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C First Bound) as Keep. destruct sig.
    + exact (IHd _ _ _ D Rest Keep).
    + inversion Rest; subst. exact Keep.
    + inversion Rest; subst. exact Keep.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [value [_ Branch]]. destruct value.
    + exact (IHc _ _ _ C Branch Bound).
    + exact (IHd _ _ _ D Branch Bound).
  - destruct (bind_ok Run) as [value [_ Branch]]. destruct value.
    + destruct (bind_ok Branch) as [[sig mid] [Body Rest]].
      pose proof (IHc _ _ _ Safe Body Bound) as Keep. destruct sig.
      * exact (Sound (While b c) mid r t Safe Rest Keep).
      * inversion Rest; subst. exact Keep.
      * inversion Rest; subst. exact Keep.
    + inversion Branch; subst. exact Bound.
  - inversion Run; subst. exact Bound.
  - destruct (bind_ok Run) as [vs [_ Result]]. inversion Result; subst. exact Bound.
  - destruct (bind_ok Run) as [vs [_ Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    inversion Result; subst. rewrite setLocs_heap.
    exact (call p fuel f vs s rs mid Program Push Sound Safe Call Bound).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
  - destruct (bind_ok Run) as [v [_ Result]]. inversion Result; subst. exact Bound.
  - destruct (bind_ok Run) as [u [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct (bound j (words (heap s) (tierA a u))); [|discriminate].
    inversion Result; subst. unfold other in Safe. apply negb_true_iff, Nat.eqb_neq in Safe.
    exact (update_other _ _ _ (set64_heap_update (heap s) (tierA a u) j v) Safe Bound).
  - destruct (bind_ok Run) as [d [Dest Rest0]]. destruct (bind_ok Rest0) as [i [_ Rest1]].
    destruct (bind_ok Rest1) as [a [_ Rest2]]. destruct (bind_ok Rest2) as [j [_ Rest3]].
    destruct (bind_ok Rest3) as [v [_ Result]].
    destruct (blockBound i v (words (heap s) d) && blockBound j v (words (heap s) a)); [|discriminate].
    inversion Result; subst.
    exact (update_other _ _ _ (copy64_heap_update (Z.to_nat (U v)) (heap s) d i a j)
      (destination_other _ _ _ Safe Dest) Bound).
  - destruct (bind_ok Run) as [d [Dest Rest0]]. destruct (bind_ok Rest0) as [i [_ Rest1]].
    destruct (bind_ok Rest1) as [j [_ Rest2]]. destruct (bind_ok Rest2) as [v [_ Result]].
    destruct (blockBound i v (words (heap s) d) && blockBound j v (src8 (heap s) source)); [|discriminate].
    inversion Result; subst.
    exact (update_other _ _ _ (copy8w_heap_update (Z.to_nat (U v)) (heap s) d i (src8 (heap s) source) j)
      (destination_other _ _ _ Safe Dest) Bound).
  - destruct (bind_ok Run) as [vi [_ Rest]]. destruct (bind_ok Rest) as [ve [_ Result]].
    destruct ((U vi <=? U ve)%Z && (U ve <=? Z.of_nat (List.length (src8 (heap s) source)))%Z); [|discriminate].
    inversion Result; subst. exact Bound.
  - destruct (bind_ok Run) as [u [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a u))))%Z); [|discriminate].
    inversion Result; subst. unfold other in Safe. apply negb_true_iff, Nat.eqb_neq in Safe.
    exact (update_other _ _ _ (set32_heap_update (heap s) (tierA a u) j v) Safe Bound).
Qed.

Lemma execution p fuel : programSafe p = true -> PushLookup p -> SafeExec (exec p fuel).
Proof.
  intros Program Push. induction fuel as [|fuel IH].
  - intros c s r t Safe Run. discriminate.
  - exact (single_step p fuel Program Push IH).
Qed.

Theorem run_bound p fuel name args m values final :
  programSafe p = true -> PushLookup p -> allowed name = true ->
  run p fuel name args m = Ok (values,final) ->
  PendingBound m -> PendingBound final.
Proof.
  intros Program Push Allowed Run Bound. unfold run in Run.
  destruct (bind_ok Run) as [[rs mid] [Call Result]].
  inversion Result; subst values final.
  exact (call p fuel name args _ rs mid Program Push (execution p fuel Program Push) Allowed Call Bound).
Qed.
End AguaLPendingProgram.
Print Assumptions AguaLPendingProgram.run_bound.
