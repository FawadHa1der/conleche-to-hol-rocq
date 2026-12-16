(** A nested inference can reuse the suffix of the physical stack.
    A caller only needs its saved top and all earlier entries. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLPendingWorkerGraphCode AguaLPendingStackWriters AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLPendingWorkerGraphCode AguaLPendingStackWriters.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStackSafe.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingStackWriters.
Local Opaque AguaCheckerSourceProgram W U exec invoke set64.

Definition top m := readWord m (tier0 1) (W 137).
Definition Prefix m t := forall i, U i < U (top m) ->
  readWord t (tier0 145) i = readWord m (tier0 145) i.
Definition Frame m t := top t = top m /\ Prefix m t.
Definition Calls k := forall f vs s replies t, ordinaryCall f || leaf f = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) -> Frame (heap s) (heap t).
Definition Safe k := forall c s r t, F.safe c = true ->
  exec P k c s = Ok (r,t) -> Frame (heap s) (heap t).
Lemma refl m : Frame m m.
Proof. split;[reflexivity|intros i _;reflexivity]. Qed.
Lemma chain m t w : Frame m t -> Frame t w -> Frame m w.
Proof.
  intros [A B] [C D]. split;[exact (eq_trans C A)|].
  intros i Below. assert (Later : U i < U (top t)) by (rewrite A;exact Below).
  exact (eq_trans (D i Later) (B i Below)).
Qed.
Lemma fixed m t : Fixed m t -> Frame m t.
Proof.
  intros [Words Top]. split;[exact Top|]. intros i _. unfold readWord. now rewrite Words.
Qed.
Lemma leaf_frame k f vs s replies t : leaf f = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) -> Frame (heap s) (heap t).
Proof.
  intros Leaf Run. exact (fixed _ _ (hidden_frame _ _ _ _ _ _ (leaf_hidden _ Leaf) Run)).
Qed.
Lemma zero : Safe 0.
Proof. intros c s r t _ Run. rewrite exec_zero in Run. discriminate. Qed.
Lemma next k : Safe k -> Calls k -> Safe (Datatypes.S k).
Proof.
  intros IH Callees c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros s r t Checked Run; rewrite exec_unroll in Run; cbn [F.safe] in Checked;
    try discriminate Checked; cbn [step] in Run.
  - injection Run as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact (refl (heap s)).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a)));[|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (fixed _ _ (F.plain _ _ _ _ _ v Checked Index)).
  - apply andb_true_iff in Checked as [A B]. destruct (bind_ok Run) as [[flag mid] [First Rest]].
    assert (After : Frame (heap s) (heap mid)).
    { refine (IHc s flag mid A _). rewrite exec_unroll. exact First. }
    destruct flag.
    + refine (chain _ _ _ After (IHd mid r t B _)). rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Checked as [A B]. destruct (bind_ok Run) as [value [_ Result]].
    destruct value.
    + refine (IHc s r t A _). rewrite exec_unroll. exact Result.
    + refine (IHd s r t B _). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [_ Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Frame (heap s) (heap mid)).
      { refine (IHc s flag mid Checked _). rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (chain _ _ _ After (IH (While b c) mid r t Checked Rest)).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. apply refl.
  - injection Run as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. apply refl.
  - destruct (bind_ok Run) as [values [_ Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (Callees f values s replies mid Checked Call).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (fixed _ _ (F.packed _ a u i e value j v Checked)).
Qed.
End AguaLPendingStackSafe.
Print Assumptions AguaLPendingStackSafe.next AguaLPendingStackSafe.leaf_frame.
