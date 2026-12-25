(** A fixed dictionary spans a selected prefix and a proposed batch.
    The graph is newest first. The prefix's actual environment may have
    arbitrary unrelated rows. Numeric positions count only selected
    rows, including in the body of a newly appended declaration. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead PickAdmit SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition range ns lo hi (P:name->Prop) :=
  forall i,lo<=i -> i<hi -> P (at_name ns i).
Definition distinct_to ns m :=
  forall i j, i<j -> j<m -> at_name ns i<>at_name ns j.
Definition clear_at ns env lo hi := range ns lo hi (fun n=>find_decl n env=None).
Definition ready ns a env gs :=
  PickRead.visible ns a env gs /\ clear_at ns env (length gs) (length ns).

Lemma unique ns : distinct_to ns (length ns) <-> separate ns.
Proof.
  unfold separate. rewrite (NoDup_nth ns NameAnon). split.
  - intros ok i j lt le eq. destruct (Nat.lt_trichotomy i j) as [x|[->|x]].
    + exact (False_rect _ (ok i j x le eq)).
    + reflexivity.
    + exact (False_rect _ (ok j i x lt (eq_sym eq))).
  - intros ok i j lt le eq. pose proof (ok i j ltac:(lia) le eq). lia.
Qed.

Lemma separate_prefix ns k : k<=length ns ->
  (distinct_to ns k <-> separate (firstn k ns)).
Proof.
  intro len. rewrite <-unique,length_firstn,Nat.min_l by assumption.
  assert (same:forall i,i<k -> at_name (firstn k ns) i=at_name ns i).
  { intros i lt. unfold at_name.
    pose proof (@app_nth1 name (firstn k ns) (skipn k ns) NameAnon i
      ltac:(rewrite length_firstn;lia)) as eq. now rewrite firstn_skipn in eq. }
  unfold distinct_to. split;intros ok i j lt le.
  - rewrite !same by lia. now apply ok.
  - rewrite <- (same i ltac:(lia)),<-(same j le). now apply ok.
Qed.

Lemma lift_calls ns k w x : below k w -> k<=length ns ->
  calls (firstn k ns) w x=calls ns w x.
Proof.
  intros small len. induction small as [|i u lt _ ih];[reflexivity|].
  cbn [calls]. rewrite ih. unfold call,at_name.
  pose proof (@app_nth1 name (firstn k ns) (skipn k ns) NameAnon i
    ltac:(rewrite length_firstn;lia)) as eq. now rewrite firstn_skipn in eq;rewrite eq.
Qed.

Lemma lift_visible ns k a env gs : valid gs -> length gs<=k -> k<=length ns ->
  (PickRead.visible (firstn k ns) a env gs <-> PickRead.visible ns a env gs).
Proof.
  induction gs as [|w xs ih];[tauto|].
  intros [small old] le len. cbn [length] in le. cbn [PickRead.visible].
  rewrite (ih old ltac:(lia) len).
  assert (bound:below k w) by (eapply Forall_impl;[|exact small];cbn;intros;lia).
  unfold node,value,at_name. rewrite lift_calls by assumption.
  pose proof (@app_nth1 name (firstn k ns) (skipn k ns) NameAnon (length xs)
    ltac:(rewrite length_firstn;lia)) as eq.
  rewrite firstn_skipn in eq. now rewrite eq.
Qed.

Lemma initial ns a env gs : length gs<=length ns ->
  (PickRead.accept (firstn (length gs) ns) a env=Some gs <->
   distinct_to ns (length gs) /\ valid gs /\ PickRead.visible ns a env gs).
Proof.
  intro len. rewrite PickRead.slice,separate_prefix,length_firstn,Nat.min_l by assumption.
  split.
  - intros [sep [_ [good seen]]]. split;[assumption|]. split;[assumption|].
    now apply (proj1 (@lift_visible ns (length gs) a env gs good (le_n _) len)).
  - intros [sep [good seen]]. split;[assumption|]. split;[reflexivity|].
    split;[assumption|].
    now apply (proj2 (@lift_visible ns (length gs) a env gs good (le_n _) len)).
Qed.

Section Batch.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (old:graph).

Fixpoint requests (more:graph) :=
  match more with
  | []=>[]
  | w::gs=>requests gs++[request ns a (length (gs++old)) w]
  end.
Fixpoint install (more:graph) :=
  match more with
  | []=>env
  | w::gs=>node ns a (length (gs++old)) w::install gs
  end.

Lemma split_requests more : inputs ns a (more++old)=inputs ns a old++requests more.
Proof. induction more;[now rewrite app_nil_r|]. cbn [List.app inputs requests]. now rewrite IHmore,app_assoc. Qed.

Lemma persists more n d : find_decl n env=Some d ->
  (forall i,length old<=i -> i<length (more++old) -> n<>at_name ns i) ->
  find_decl n (install more)=Some d.
Proof.
  intros hit. induction more as [|w xs ih];[trivial|].
  cbn [List.app length install node entry exposed find_decl decl_name]. intro away.
  destruct (name_eqb n (at_name ns (length (xs++old)))) eqn:e.
  - apply name_eqb_eq in e. exfalso. exact (away (length (xs++old)) ltac:(rewrite length_app;lia) ltac:(lia) e).
  - apply ih. intros i le lt. apply away;lia.
Qed.

Lemma initial_hit more : PickRead.visible ns a env old ->
  forall i,i<length (more++old) -> find_decl (at_name ns i) (install more)<>None.
Proof.
  intro seen. induction more as [|w xs ih];intros i lt.
  - destruct (@PickRead.lookup ns a env old i seen lt) as [u hit]. cbn [install]. congruence.
  - cbn [List.app length] in lt. cbn [install find_decl node entry exposed decl_name].
    destruct (name_eqb (at_name ns i) _) eqn:e;[discriminate|]. apply ih.
    destruct (Nat.eq_dec i (length (xs++old))) as [->|ne];[now rewrite name_eqb_refl in e|lia].
Qed.

Lemma empty more n : find_decl n (install more)=None -> find_decl n env=None.
Proof.
  induction more as [|w xs ih];[trivial|].
  cbn [install find_decl]. destruct (name_eqb _ _);[discriminate|exact ih].
Qed.

Lemma carry more P : range ns (length old) (S (length (more++old))) P <->
  range ns (length old) (length (more++old)) P /\ P (at_name ns (length (more++old))).
Proof.
  unfold range. split.
  - intros all. split;[intros;apply all;lia|apply all;rewrite ?length_app;lia].
  - intros [before next] i le lt. destruct (Nat.eq_dec i (length (more++old))) as [->|ne].
    + assumption.
    + apply before;lia.
Qed.

Lemma extend_visible gs tail w : separate ns -> length gs<length ns ->
  PickRead.visible ns a tail gs ->
  PickRead.visible ns a (node ns a (length gs) w::tail) (w::gs).
Proof.
  intros sep lt seen. split.
  - remember (length gs) as m. assert (le:length gs<=m) by lia. clear Heqm.
    induction gs as [|u xs ih];[exact I|]. destruct seen as [prior current].
    cbn [length] in le. split;[apply ih;auto;lia|].
    cbn [find_decl node entry exposed decl_name]. rewrite PickTable.distinct by (try assumption;lia).
    exact current.
  - cbn [find_decl node entry exposed decl_name]. now rewrite name_eqb_refl.
Qed.

Lemma after more : separate ns -> ready ns a env old -> length (more++old)<=length ns ->
  ready ns a (install more) (more++old).
Proof.
  intros sep start. induction more as [|w xs ih];[now intros|].
  cbn [List.app length]. intro len. destruct (ih ltac:(lia)) as [seen free].
  split;[now apply extend_visible|].
  intros i le lt. cbn [length] in le. cbn [install find_decl node entry exposed decl_name].
  rewrite PickTable.distinct by (try assumption;lia). apply free;lia.
Qed.
End Batch.

Lemma found ns a env gs w : PickRead.visible ns a env gs -> below (length gs) w ->
  Forall (SpineInfer.found env) (edges ns a w).
Proof.
  intros seen bound. unfold edges. induction bound as [|j u lt _ ih];constructor;[|exact ih].
  destruct (@PickRead.lookup ns a env gs j seen lt) as [v get]. exists exposed,(value ns a v). exact get.
Qed.

Print Assumptions unique.
Print Assumptions separate_prefix.
Print Assumptions lift_calls.
Print Assumptions lift_visible.
Print Assumptions initial.
Print Assumptions split_requests.
Print Assumptions persists.
Print Assumptions initial_hit.
Print Assumptions empty.
Print Assumptions carry.
Print Assumptions extend_visible.
Print Assumptions after.
Print Assumptions found.
