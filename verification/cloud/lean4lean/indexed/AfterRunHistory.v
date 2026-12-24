(** Public admission and semantic validation coincide at the maximum
    cost, subject to the name policy. Invalid prefixes cannot be
    repaired. Batch permutation preserves success at every fuel. *)
From Stdlib Require Import List Arith Bool Lia Sorting.Permutation.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import LimitDecl LimitGate PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream Arrows AtomView AtomAdmit
  MotiveDeclHistory AfterBase AfterHistory AfterBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AfterRun.
From Joint Require HorizonAdmit.

Section Histories.
Context {env:environment} (formed:chunks env) (mem:In small env).

Theorem checked xs f out :
  (realizable env /\ execute f env xs=Accept out <->
   out=install env xs /\ certifiable out /\ Forall allowed xs /\ limit xs<=f).
Proof.
  split.
  - intros [old ok].
    destruct (proj2 (validation formed) old) as (tr & E & state).
    pose proof (family_lookup formed mem state) as live.
    apply (@accepted env xs f out live) in ok as (ind & safe & room & ->).
    rewrite (validation (AfterBatch.formed xs formed)),(batch xs formed mem). tauto.
  - intros (-> & cert & safe & room).
    destruct (proj1 (certified_batch xs formed mem) cert) as [base ind].
    split;[exact (realize base)|].
    destruct base as (tr & E & state).
    apply (@accepted env xs f _ (family_lookup formed mem state)). tauto.
Qed.

Section Valid.
Hypothesis old : realizable env.

Theorem realizable_iff xs f out :
  (execute f env xs=Accept out <->
   out=install env xs /\ realizable out /\ Forall allowed xs /\ limit xs<=f).
Proof.
  pose proof (checked xs f out) as eq. split.
  - intro ok. destruct (proj1 eq (conj old ok)) as [id [cert rest]].
    exact (conj id (conj (realize cert) rest)).
  - intros [id [real rest]]. assert (cert : certifiable out).
    { subst out. now apply (validation (AfterBatch.formed xs formed)). }
    exact (proj2 (proj2 eq (conj id (conj cert rest)))).
Qed.

Theorem certifiable_iff xs f out :
  (execute f env xs=Accept out <->
   out=install env xs /\ certifiable out /\ Forall allowed xs /\ limit xs<=f).
Proof. pose proof (checked xs f out) as eq. tauto. Qed.

Theorem sharp xs : certifiable (install env xs) -> Forall allowed xs ->
  (execute (limit xs) env xs=Accept (install env xs)) /\
  (forall f out, f<limit xs -> execute f env xs<>Accept out).
Proof.
  intros cert safe. split.
  - apply certifiable_iff. auto.
  - intros f out low ok. apply certifiable_iff in ok as (_ & _ & _ & le). lia.
Qed.

Theorem eventual xs :
  ((exists f out, execute f env xs=Accept out) <->
   certifiable (install env xs) /\ Forall allowed xs).
Proof.
  split.
  - intros (f & out & ok).
    apply certifiable_iff in ok as (-> & valid & safe & _). auto.
  - intros [valid safe]. exists (limit xs),(install env xs).
    exact (proj1 (sharp valid safe)).
Qed.
End Valid.
End Histories.

Section Permute.
Context {xs ys:list item} (p:Permutation xs ys).

Lemma all (P:item->Prop) : Forall P xs <-> Forall P ys.
Proof.
  rewrite !Forall_forall. split;intros h i hit.
  - exact (h i (Permutation_in _ (Permutation_sym p) hit)).
  - exact (h i (Permutation_in _ p hit)).
Qed.

Theorem same_limit : limit xs=limit ys.
Proof.
  apply Nat.le_antisymm.
  - rewrite limit_spec,all,<-limit_spec. reflexivity.
  - rewrite limit_spec,<-all,<-limit_spec. reflexivity.
Qed.

Lemma same_conditions env : independent env xs <-> independent env ys.
Proof.
  unfold independent. rewrite all. split;intros [unique good];split;try assumption.
  - exact (Permutation_NoDup (Permutation_map key p) unique).
  - exact (Permutation_NoDup (Permutation_map key (Permutation_sym p)) unique).
Qed.

Theorem same_success env f : find_decl nameB env=Some indB ->
  ((exists out, execute f env xs=Accept out) <->
   (exists out, execute f env ys=Accept out)).
Proof.
  intro live. rewrite !succeeds by assumption.
  now rewrite same_conditions,all,same_limit.
Qed.

Theorem same_entries env : Permutation (install env xs) (install env ys).
Proof.
  induction p as [|i a b h ih|i j a|a b c h1 ih1 h2 ih2];cbn [install];unfold put,add in *.
  - apply Permutation_refl.
  - apply perm_skip. auto.
  - apply perm_swap.
  - exact (Permutation_trans (ih1 h1) (ih2 h2)).
Qed.
End Permute.

Print Assumptions checked.
Print Assumptions realizable_iff.
Print Assumptions certifiable_iff.
Print Assumptions sharp.
Print Assumptions eventual.
Print Assumptions same_limit.
Print Assumptions same_success.
Print Assumptions same_entries.
