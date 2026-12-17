(** The installation transition sets the active cursor to the
    scratch pool. Recover its actual tier at all selected sites
    without assuming that the whole installer succeeds. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceCursor AguaLPendingGraphBoundary AguaLAbiLayout
  AguaLPendingSliceHandoff AguaLPendingSliceScratch AguaLPendingScratchPool
  AguaLPendingSlicePoolTier AguaLPendingTempListAfterTier
  AguaCheckerSourceProgram AguaCheckerSourcePart025.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceCursor
  AguaLAbiLayout AguaLPendingSliceHandoff AguaLPendingSliceScratch AguaLPendingTempListAfterTier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterHigh.
Local Notation P := AguaCheckerSourceProgram.
Local Notation tag := AguaLPendingSlicePoolTier.tag.
Lemma jump : direct "install_step_go" = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke outside direct.
Definition Entered f s := direct f = true /\ tag s = W 1.
Fixpoint Route k c s {struct c} : Prop :=
  match c with
  | Seq a b => Route k a s /\ forall mid,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,mid) -> Route k b mid
  | Ite _ a b => Route k a s /\ Route k b s
  | While _ a => independent a = true
  | Call _ f _ => outside f = true \/ Entered f s
  | _ => True
  end.
Lemma unrelated k c s : independent c = true -> Route k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [independent] in Good; cbn [Route]; try exact I.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
  - left. exact Good.
Qed.
Lemma opening k s t :
  step P (exec P k) (Call [6%nat] "scratch_enter" []) s = Ok (Normal,t) ->
  tag t = W 1.
Proof.
  intro Run. cbn [step evalArgs bind] in Run.
  destruct (invoke P (exec P k) "scratch_enter" [] s) as [[vs mid]|err] eqn:CallAt;
    cbn [bind] in Run; [|discriminate].
  injection Run as End. subst t. change (tag mid = W 1).
  exact (proj1 (AguaLPendingScratchPool.high _ _ _ _ CallAt)).
Qed.
Lemma entry f fd k s :
  lookup P f = Some fd -> outside f = true -> Route k (body fd) s.
Proof.
  intros Find Above. destruct (String.eqb f "install_step") eqn:Special.
  - apply String.eqb_eq in Special. subst f. rewrite setup in Find. injection Find as Eq. subst fd.
    destruct setup_calls as (Count & Flush & Enter & NoneCall & SomeCall).
    cbn [body AguaCheckerSourceFn0804].
    split; [left;exact Count|]. intros counted _.
    split; [left;exact Flush|]. intros flushed _.
    split; [left;exact Enter|]. intros opened Scratch.
    split; [right;exact (conj jump (opening _ _ _ Scratch))|]. intros checkedState _.
    split; [split;left;assumption|]. intros last _. exact I.
  - exact (unrelated _ _ _ (found _ check _ _ Find Above Special)).
Qed.

Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Inside owner c s := direct owner = true /\ flag_safe c = true /\ tag s = W 1.
Lemma preserve owner k c s t :
  At owner (Datatypes.S k) c s ->
  Inside owner c s -> step P (exec P k) c s = Ok (Normal,t) -> tag t = W 1.
Proof.
  intros Path [Main [Good Open]] Run. refine (eq_trans _ Open).
  rewrite <- exec_unroll in Run.
  exact (AguaLPendingTempListAfterTier.sound input pins _ c owner s Normal t Path Main Good Run).
Qed.
Theorem reached owner k c s :
  At owner k c s ->
  (outside owner = true /\ Route k c s) \/ Inside owner c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - left. exact (conj root (entry _ _ _ _ Lookup root)).
  - destruct IH as [[Above [One Two]]|[Direct [Good Open]]].
    + left. exact (conj Above One).
    + unfold flag_safe in Good. cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
      right. exact (conj Direct (conj A Open)).
  - destruct IH as [[Above [One Two]]|[Direct [Good Open]]].
    + left. exact (conj Above (Two mid Prefix)).
    + unfold flag_safe in Good. cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
      right. exact (conj Direct (conj B (preserve owner k c s mid
        (@First _ _ _ _ _ _ _ _ _ Parent) (conj Direct (conj A Open)) Prefix))).
  - destruct IH as [[Above [One Two]]|[Direct [Good Open]]].
    + left. split;[exact Above|]. destruct b;assumption.
    + unfold flag_safe in Good. cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
      right. split;[exact Direct|]. split;[destruct b;[exact A|exact B]|exact Open].
  - destruct IH as [[Above Quiet]|Good].
    + left. exact (conj Above (unrelated _ _ _ Quiet)).
    + right. exact Good.
  - destruct IH as [[Above Quiet]|Good].
    + left. exact (conj Above Quiet).
    + right. exact (conj (proj1 Good) (conj (proj1 (proj2 Good))
        (preserve owner k c s mid (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) Good Prefix))).
  - assert (Choice : outside name = true \/ Entered name s).
    { destruct IH as [[Above RouteAt]|[_ Good]];[exact RouteAt|right;exact Good]. }
    destruct Choice as [Above|[Keep Open]].
    + left. exact (conj Above (entry _ _ _ _ Lookup Above)).
    + right. exact (conj Keep (conj (AguaLPendingTempListAfterTier.closed name fd Keep Lookup) Open)).
Qed.
Theorem high owner k c s :
  At owner k c s -> outside owner = false -> tag s = W 1.
Proof.
  intros Path Pick. destruct (reached _ _ _ _ Path) as [[Above _]|[_ [_ Open]]].
  - rewrite Pick in Above. discriminate Above.
  - exact Open.
Qed.
End Actual.
End AguaLPendingTempListAfterHigh.
Print Assumptions AguaLPendingTempListAfterHigh.jump
  AguaLPendingTempListAfterHigh.reached
  AguaLPendingTempListAfterHigh.high.
