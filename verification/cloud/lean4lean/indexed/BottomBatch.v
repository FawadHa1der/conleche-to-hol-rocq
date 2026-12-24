(** Interleaved histories. An original bottom program has no global
    dependencies. Only the indexed programs need the B family. *)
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

Inductive packet := plain (i:item) | indexed (i:item).

Definition key p := match p with plain i | indexed i => AfterBatch.key i end.
Definition put env p :=
  match p with
  | plain i => BottomAdmit.add env (key p) (mode i) (term i) (header i)
  | indexed i => AfterBatch.put env i
  end.

Definition good p :=
  match p with
  | plain i => mode i=assumption \/
      DLeafDecide.synth BottomWorld.bit [] (term i) =
        Some (DLeafSimple.classify BottomWorld.bit (header i))
  | indexed i => AfterBatch.good i
  end.

Definition ready (env:environment) p := match p with plain _ => True | indexed _ => In small env end.

Lemma one env p : chunks env -> ready env p ->
  (realizable (put env p) <->
   realizable env /\ find_decl (key p) env=None /\ good p).
Proof.
  destruct p as [i|i];intros c dep.
  - exact (@BottomHistory.exact env _ _ _ _ c).
  - exact (@AfterBatch.one env i c dep).
Qed.

Fixpoint install env xs :=
  match xs with [] => env | p::ys => put (install env ys) p end.

Lemma formed env xs : chunks env -> chunks (install env xs).
Proof.
  intro h. induction xs as [|[i|i] xs ih];[assumption| |];apply constant_ok;assumption.
Qed.

Lemma present env xs i : ready env i -> ready (install env xs) i.
Proof.
  destruct i;[auto|]. cbn [ready]. intro h. induction xs as [|[j|j] xs ih];[assumption| |];right;assumption.
Qed.

Definition declaration p := match p with
  | plain i => entry (mode i) (key p) [] (BottomView.paint (header i)) (BottomView.body (term i))
  | indexed i => entry (mode i) (key p) [] (paint (label i) (header i)) (body (label i) (term i))
  end.

Lemma lookup env p n :
  find_decl n (put env p)=
    if name_eqb n (key p) then Some (declaration p) else find_decl n env.
Proof.
  destruct p as [i|i];cbn [put key declaration];unfold BottomAdmit.add,AfterBatch.put,AfterHistory.add;
    destruct (mode i);reflexivity.
Qed.

Lemma fresh env xs n :
  find_decl n (install env xs)=None <->
  ~In n (map key xs) /\ find_decl n env=None.
Proof.
  induction xs as [|i xs ih];[cbn;tauto|].
  cbn [install map In]. rewrite lookup. destruct (name_eqb n (key i)) eqn:h.
  - apply name_eqb_eq in h. split;[discriminate|intros [bad _];apply False_ind,bad;auto].
  - assert (ne : key i <> n) by (intro e;rewrite e,name_eqb_refl in h;discriminate).
    rewrite ih. tauto.
Qed.

Definition independent env xs :=
  NoDup (map key xs) /\ Forall (fun i => find_decl (key i) env=None /\ good i) xs.

Theorem batch env xs : chunks env -> Forall (ready env) xs ->
  (realizable (install env xs) <-> realizable env /\ independent env xs).
Proof.
  intros c h. unfold independent.
  induction xs as [|i xs ih].
  - cbn [install map]. split;[intro r;repeat split;try constructor;assumption|tauto].
  - rewrite Forall_cons_iff in h. destruct h as [need all].
    cbn [install map]. rewrite (one (formed xs c) (present xs need)),(ih all),fresh.
    rewrite NoDup_cons_iff,Forall_cons_iff. tauto.
Qed.

Theorem certified_batch env xs : chunks env -> Forall (ready env) xs ->
  (certifiable (install env xs) <-> certifiable env /\ independent env xs).
Proof.
  intros c h. rewrite (validation (formed xs c)),(validation c). now apply batch.
Qed.

Theorem reorder env xs ys : chunks env -> Forall (ready env) xs -> Permutation xs ys ->
  (realizable (install env xs) <-> realizable (install env ys)) /\
  (certifiable (install env xs) <-> certifiable (install env ys)).
Proof.
  intros c h perm.
  assert (same : independent env xs <-> independent env ys).
  { unfold independent. rewrite !Forall_forall. split;intros [unique all];split.
    - exact (Permutation_NoDup (Permutation_map key perm) unique).
    - intros i hit. exact (all i (Permutation_in _ (Permutation_sym perm) hit)).
    - exact (Permutation_NoDup (Permutation_map key (Permutation_sym perm)) unique).
    - intros i hit. exact (all i (Permutation_in _ perm hit)). }
  assert (hy : Forall (ready env) ys) by (rewrite <-perm;assumption).
  rewrite !batch,!certified_batch by assumption. now rewrite same.
Qed.

Print Assumptions lookup.
Print Assumptions one.
Print Assumptions fresh.
Print Assumptions batch.
Print Assumptions certified_batch.
Print Assumptions reorder.
