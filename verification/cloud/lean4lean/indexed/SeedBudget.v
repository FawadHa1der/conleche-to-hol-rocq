(** An operator traverses a finite prefix of visible declarations.
    Even in an uncertified table with shadowing, no unfolded name
    can occur twice in this prefix. The argument uses lookup alone. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SpineInfer PolicyLink.
From Joint Require Import SeedGraph SeedCost.
From Joint Require ReferenceWhnf PrefixMatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

(** Count the open prefix even when a native hook would stop earlier.
    At an assumption the stored target need not agree with the graph. *)
Fixpoint names r :=
  match r with
  | direct a=>if ReferenceWhnf.opens (kind a) then [label r] else []
  | alias e s j=>if ReferenceWhnf.opens s then label r::names j else []
  end.

Lemma unfold_names r : names r=
  if ReferenceWhnf.opens (style_of r) then
    label r::match r with direct _=>[] | alias _ _ j=>names j end
  else [].
Proof. destruct r;reflexivity. Qed.

Lemma same env n s t T U x y : present env n s T x -> present env n t U y ->
  ReferenceWhnf.opens s=ReferenceWhnf.opens t /\ (ReferenceWhnf.opens s=true -> x=y).
Proof.
  unfold present. destruct s,t;cbn [entry ReferenceWhnf.opens];split;congruence.
Qed.

Lemma head env r t : installed env r -> installed env t -> label r=label t ->
  ReferenceWhnf.opens (style_of r)=ReferenceWhnf.opens (style_of t) /\
  (ReferenceWhnf.opens (style_of r)=true -> rhs r=rhs t).
Proof.
  intros first second eq. apply found_head in first. rewrite eq in first.
  exact (same first (found_head second)).
Qed.

Lemma fixed env r t : installed env r -> installed env t -> label r=label t ->
  names r=names t.
Proof.
  revert t. induction r as [a|e s j ih];intros t one two eq;
    destruct (head one two eq) as [agree body_eq];
    rewrite (unfold_names _),(unfold_names t),<-agree,eq;
    destruct (ReferenceWhnf.opens _) eqn:op;try reflexivity;
    specialize (body_eq eq_refl);f_equal.
  - destruct t as [b|f w l];[reflexivity|].
    cbn [rhs] in body_eq. unfold code in body_eq. destruct (replacement a);discriminate.
  - destruct t as [b|f w l].
    + cbn [rhs] in body_eq. unfold code in body_eq. destruct (replacement b);discriminate.
    + apply ih;[exact (proj2 one)|exact (proj2 two)|].
      cbn [rhs const] in body_eq. now injection body_eq.
Qed.

Lemma suffix env r n : installed env r -> In n (names r) ->
  exists t,installed env t /\ label t=n /\ length (names t)<=length (names r).
Proof.
  induction r as [a|e s j ih];intros hit mem.
  - assert (eq:label (direct a)=n).
    { cbn [names] in mem. destruct (ReferenceWhnf.opens (kind a));cbn [In] in mem;tauto. }
    exists (direct a). auto.
  - cbn [names] in mem|-*. destruct (ReferenceWhnf.opens s) eqn:op;[|contradiction].
    destruct mem as [eq|sub].
    + exists (alias e s j). cbn [names]. rewrite op. auto.
    + destruct (ih (proj2 hit) sub) as (t & ok & eq & le).
      exists t. split;[assumption|]. split;[assumption|]. cbn [length]. lia.
Qed.

Lemma distinct env r : installed env r ->
  NoDup (names r) /\ incl (names r) (map decl_name env).
Proof.
  intro hit. split.
  - induction r as [a|e s j ih].
    + cbn [names]. destruct (ReferenceWhnf.opens (kind a));repeat constructor;intro bad;contradiction.
    + cbn [names]. destruct (ReferenceWhnf.opens s) eqn:op;[|constructor].
      constructor;[|exact (ih (proj2 hit))]. intro mem.
      destruct (suffix (proj2 hit) mem) as (t & ok & eq & le).
      rewrite (fixed ok hit eq) in le. cbn [names] in le. rewrite op in le. cbn [length] in le. lia.
  - intros n mem. destruct (suffix hit mem) as (t & ok & <- & _).
    destruct (PrefixMatch.lookup (found_head ok)) as [inside eq].
    rewrite eq. now apply in_map.
Qed.

Lemma fits env r : installed env r -> length (names r)<=length env.
Proof.
  intro hit. destruct (distinct hit) as [nd cover].
  pose proof (NoDup_incl_length nd cover) as le. now rewrite length_map in le.
Qed.

Lemma count env p r z q : installed env r -> steps (scan p r z q)<=length (names r)+steps q.
Proof.
  revert p. induction r as [a|e s j ih];intros p hit;cbn [scan names];unfold apply_head.
  - unfold direct_next. destruct (trap (direct a) z), (replacement a);
      cbn [style_of];destruct (ReferenceWhnf.opens (kind a));cbn [length steps enter evaluate_at];lia.
  - specialize (ih false (proj2 hit)). destruct (trap (alias e s j) z);
      cbn [style_of];destruct (ReferenceWhnf.opens s);cbn [length steps enter];lia.
Qed.

Theorem budget env p r z q : installed env r ->
  steps (scan p r z q)<=length env+steps q.
Proof.
  intro hit. pose proof (@count env p r z q hit). pose proof (fits hit). lia.
Qed.

Print Assumptions unfold_names.
Print Assumptions same.
Print Assumptions head.
Print Assumptions fixed.
Print Assumptions suffix.
Print Assumptions distinct.
Print Assumptions fits.
Print Assumptions count.
Print Assumptions budget.
