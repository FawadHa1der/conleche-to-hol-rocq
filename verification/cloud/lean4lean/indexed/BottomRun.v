(** Public admission for interleaved batches and its exact relation
    to the declarative history. The label map in a plain item is ignored. *)
From Stdlib Require Import List Arith Bool Lia Sorting.Permutation.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import LimitDecl LimitGate PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream Arrows AtomView AtomAdmit
  MotiveDeclHistory AfterBase AfterHistory AfterBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require AfterRunReserved HorizonAdmit Generated.

From Joint Require BottomWorld BottomAdmit BottomHistory BottomEntry DLeafDecide DLeafSimple AfterRun.
From Joint Require Import BottomBatch.

Definition live env p :=
  match p with plain _ => True | indexed _ => find_decl nameB env=Some indB end.
Definition input p :=
  match p with plain i => BottomAdmit.input (key p) (mode i) (term i) (header i)
             | indexed i => HorizonAdmit.input i end.
Definition cost p :=
  match p with plain i => BottomAdmit.cost (mode i) (term i) (header i)
             | indexed i => AfterRun.cost i end.
Definition allowed p := name_mem (key p) reserved_names=false.
Fixpoint limit (xs:list packet) :=
  match xs with [] => 0 | p::ys => Nat.max (cost p) (limit ys) end.
Definition execute f env xs := check_declarations f env (rev (map input xs)).

Lemma single env i f out : live env i ->
  (admit f env (input i)=Accept out <->
   allowed i /\ find_decl (key i) env=None /\ good i /\ cost i<=f /\ out=put env i).
Proof.
  destruct i as [i|i];intro h.
  - exact (@BottomEntry.accepted env (AfterBatch.key i) (mode i) (term i) (header i) f out).
  - exact (@AfterRun.single env i f out h).
Qed.

Lemma stays env xs p : live env p -> independent env xs ->
  live (install env xs) p.
Proof.
  destruct p as [p|p];[auto|]. cbn [live]. intro hit.
  unfold independent. induction xs as [|i xs ih];[auto|].
  cbn [install map]. rewrite NoDup_cons_iff,Forall_cons_iff,lookup.
  intros [[outside unique] [[free _] valid]].
  destruct (name_eqb nameB (key i)) eqn:q;[|apply ih;auto].
  apply name_eqb_eq in q. rewrite <-q,hit in free. discriminate.
Qed.

Lemma independent_cons env i xs :
  independent env (i::xs) <->
  independent env xs /\ find_decl (key i) (install env xs)=None /\ good i.
Proof.
  unfold independent. cbn [map]. rewrite NoDup_cons_iff,Forall_cons_iff,fresh. tauto.
Qed.

Theorem accepted env xs f out : Forall (live env) xs ->
  (execute f env xs=Accept out <->
    independent env xs /\ Forall allowed xs /\ limit xs<=f /\ out=install env xs).
Proof.
  intro live. revert out. induction xs as [|i xs ih];intro out.
  - unfold execute,independent. cbn [map rev check_declarations limit install].
    split;[intro eq;injection eq as <-;repeat split;try constructor;lia|].
    intros (_ & _ & _ & ->). reflexivity.
  - rewrite Forall_cons_iff in live. destruct live as [need rest_live]. specialize (ih rest_live).
    unfold execute in *. cbn [map rev limit install].
    rewrite AfterRun.snoc,independent_cons,Forall_cons_iff,Nat.max_lub_iff.
    split.
    + intros (mid & rest & last). apply ih in rest as (ok & safe & fuel & ->).
      apply (@single (install env xs) i f _ (stays need ok)) in last. tauto.
    + intros [[ok [free typed]] [[safe all] [[room fuel] ->]]].
      exists (install env xs). split;[apply ih;auto|].
      apply (@single (install env xs) i f _ (stays need ok)). auto.
Qed.

Lemma loaded env xs : chunks env -> realizable env -> Forall (ready env) xs -> Forall (live env) xs.
Proof.
  intros c old. destruct (proj2 (validation c) old) as (tr & E & state).
  rewrite !Forall_forall. intros all [i|i] mem;[exact I|].
  exact (family_lookup c (all (indexed i) mem) state).
Qed.

Theorem checked env xs f out : chunks env -> Forall (ready env) xs ->
  (realizable env /\ execute f env xs=Accept out <->
   out=install env xs /\ certifiable out /\ Forall allowed xs /\ limit xs<=f).
Proof.
  intros c needs. split.
  - intros [old ok].
    apply (@accepted env xs f out (loaded c old needs)) in ok as (ind & safe & room & ->).
    rewrite (validation (BottomBatch.formed xs c)),(batch c needs). tauto.
  - intros (-> & cert & safe & room).
    destruct (proj1 (certified_batch c needs) cert) as [base ind].
    split;[exact (realize base)|].
    apply (@accepted env xs f _ (loaded c (realize base) needs)). tauto.
Qed.

Lemma limit_spec xs f : limit xs<=f <-> Forall (fun i => cost i<=f) xs.
Proof.
  induction xs as [|i xs ih];[split;[constructor|intros;apply Nat.le_0_l]|].
  cbn [limit]. rewrite Nat.max_lub_iff,ih,Forall_cons_iff. reflexivity.
Qed.

Lemma show_exists env xs f : realizable env -> chunks env -> Forall (ready env) xs ->
  ((exists out, execute f env xs=Accept out) <->
    certifiable (install env xs) /\ Forall allowed xs /\ limit xs<=f).
Proof.
  intros old c needs. split.
  - intros [out ok]. destruct (proj1 (@checked env xs f out c needs) (conj old ok)) as [-> h]. exact h.
  - intro h. exists (install env xs).
    exact (proj2 (proj2 (@checked env xs f _ c needs) (conj eq_refl h))).
Qed.

Theorem permutation env xs ys f :
  chunks env -> realizable env -> Forall (ready env) xs -> Permutation xs ys ->
  ((exists out, execute f env xs=Accept out) <-> (exists out, execute f env ys=Accept out)).
Proof.
  intros c old needs perm.
  assert (also : Forall (ready env) ys) by (rewrite <-perm;assumption).
  rewrite (@show_exists env xs f old c needs),(@show_exists env ys f old c also).
  rewrite !limit_spec,(proj2 (BottomBatch.reorder c needs perm)).
  assert (all : forall P, Forall P xs <-> Forall P ys).
  { intro P. split;intro ok;[now rewrite <-perm|now rewrite perm]. }
  now rewrite !all.
Qed.

Print Assumptions single.
Print Assumptions stays.
Print Assumptions accepted.
Print Assumptions loaded.
Print Assumptions checked.
Print Assumptions show_exists.
Print Assumptions permutation.
