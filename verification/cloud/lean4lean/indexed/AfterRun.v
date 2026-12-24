(** Execute newest-first histories in reverse. A public declaration
    batch needs one family lookup, independent names and types, no
    reserved names and the maximum of the individual fuel costs. *)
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

Definition allowed i := name_mem (key i) reserved_names=false.
Definition cost i :=
  match mode i with
  | assumption => 2
  | _ => AtomAdmit.budget (label i) (mode i) (term i) (header i)
  end.

Fixpoint limit (xs:list item) :=
  match xs with [] => 0 | i::ys => Nat.max (cost i) (limit ys) end.

Definition execute f env xs :=
  check_declarations f env (rev (map HorizonAdmit.input xs)).

Lemma single env i f out : find_decl nameB env=Some indB ->
  (admit f env (HorizonAdmit.input i)=Accept out <->
   allowed i /\ find_decl (key i) env=None /\ good i /\ cost i<=f /\ out=put env i).
Proof.
  intro live. split.
  - intro ok. assert (safe : allowed i) by exact (AfterRunReserved.necessary ok).
    split;[assumption|]. exact (proj1 (@HorizonAdmit.accepted env i f out live safe) ok).
  - intros [safe rest]. exact (proj2 (@HorizonAdmit.accepted env i f out live safe) rest).
Qed.

Lemma preserves env i : find_decl nameB env=Some indB -> find_decl (key i) env=None ->
  find_decl nameB (put env i)=Some indB.
Proof.
  intros live fresh. unfold put,add. cbn [find_decl].
  assert (head : forall s ps ty e, decl_name (entry s (key i) ps ty e)=key i)
    by (destruct s;reflexivity).
  rewrite head. destruct (name_eqb nameB (key i)) eqn:h;[|assumption].
  apply name_eqb_eq in h. rewrite <-h,live in fresh. discriminate.
Qed.

Lemma stays env xs : find_decl nameB env=Some indB -> independent env xs ->
  find_decl nameB (install env xs)=Some indB.
Proof.
  intro live. unfold independent. induction xs as [|i xs ih];[auto|].
  cbn [install map]. rewrite NoDup_cons_iff,Forall_cons_iff.
  intros [[outside unique] [[free _] valid]].
  apply preserves;[apply ih;auto|]. rewrite fresh. auto.
Qed.

Lemma snoc f env ds d out :
  check_declarations f env (ds++[d])=Accept out <->
  exists mid, check_declarations f env ds=Accept mid /\ admit f mid d=Accept out.
Proof.
  revert env. induction ds as [|x ds ih];intro env;cbn [List.app check_declarations].
  - split.
    + intro ok. apply Generated.accepted_bind in ok as [mid [run done]].
      injection done as ->. exists env. auto.
    + intros (mid & eq & step). injection eq as <-. now rewrite step.
  - destruct (admit f env x);cbn [Syntax.bind];[apply ih| |];
      split;try discriminate;intros (? & bad & _);discriminate.
Qed.

Lemma independent_cons env i xs :
  independent env (i::xs) <->
  independent env xs /\ find_decl (key i) (install env xs)=None /\ good i.
Proof.
  unfold independent. cbn [map]. rewrite NoDup_cons_iff,Forall_cons_iff,fresh. tauto.
Qed.

Theorem accepted env xs f out : find_decl nameB env=Some indB ->
  (execute f env xs=Accept out <->
    independent env xs /\ Forall allowed xs /\ limit xs<=f /\ out=install env xs).
Proof.
  intro live. revert out. induction xs as [|i xs ih];intro out.
  - unfold execute,independent. cbn [map rev check_declarations limit install].
    split;[intro eq;injection eq as <-;repeat split;try constructor;lia|].
    intros (_ & _ & _ & ->). reflexivity.
  - unfold execute in *. cbn [map rev limit install].
    rewrite snoc,independent_cons,Forall_cons_iff,Nat.max_lub_iff.
    split.
    + intros (mid & rest & last). apply ih in rest as (ok & safe & fuel & ->).
      apply (@single (install env xs) i f _ (stays live ok)) in last. tauto.
    + intros [[ok [free typed]] [[safe all] [[room fuel] ->]]].
      exists (install env xs). split;[apply ih;auto|].
      apply (@single (install env xs) i f _ (stays live ok)). auto.
Qed.

Lemma limit_spec xs f : limit xs<=f <-> Forall (HorizonAdmit.enough f) xs.
Proof.
  induction xs as [|i xs ih];[split;[constructor|intros;apply Nat.le_0_l]|].
  cbn [limit]. rewrite Nat.max_lub_iff,ih,Forall_cons_iff. reflexivity.
Qed.

Theorem succeeds env xs f : find_decl nameB env=Some indB ->
  ((exists out, execute f env xs=Accept out) <->
   independent env xs /\ Forall allowed xs /\ limit xs<=f).
Proof.
  intro live. split.
  - intros [out ok]. apply (@accepted env xs f _ live) in ok. tauto.
  - intro ok. exists (install env xs). apply (@accepted env xs f _ live). tauto.
Qed.

Print Assumptions single.
Print Assumptions stays.
Print Assumptions snoc.
Print Assumptions accepted.
Print Assumptions limit_spec.
Print Assumptions succeeds.
