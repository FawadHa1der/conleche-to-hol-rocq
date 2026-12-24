(** The left spine controls demand. A saturated, stuck eliminator
    stays normal after any number of additional arguments. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.

Definition still ds e := forall z, ~ move ds e z.

Fixpoint root (e:VExpr) : option name :=
  match e with VConst n _ => Some n | VApp f _ => root f | _ => None end.
Fixpoint width e :=
  match e with VApp f _ => S (width f) | _ => 0 end.
Definition room ds f k :=
  (forall A b, f <> VLam A b) /\
  (entries ds Direct -> root f = Some (rec_name owner) ->
    4 <= width f \/ width f + k <= 3) /\
  (both ds -> root f = Some nameF ->
    5 <= width f \/ width f + k <= 4).

Lemma empty ds n us : (forall B, ~ body ds n B) -> still ds (VConst n us).
Proof.
  intros no y h. inversion h;subst. eapply no;eassumption.
Qed.

Lemma opaque ds n c us : find_decl n ds = Some c -> ~ transparent c ->
  still ds (VConst n us).
Proof.
  intros known shut. apply empty. intros B (d & e & get & yes & _).
  rewrite known in get. injection get as ->. contradiction.
Qed.

Lemma space ds f k : room ds f (S k) -> ~demand ds f.
Proof.
  intros [_ [un bi]] [[one [us [M [m [i ->]]]]]|[two [us [M [l [r [i ->]]]]]]].
  - specialize (un one eq_refl). cbn [partial width] in un. lia.
  - specialize (bi two eq_refl). cbn [binary width] in bi. lia.
Qed.

Lemma next ds f a k : still ds f -> room ds f (S k) ->
  still ds (VApp f a) /\ room ds (VApp f a) k.
Proof.
  intros nf free. pose proof (space free) as out. destruct free as [lam [un bi]].
  split.
  - intros z step. inversion step;subst.
    + eapply nf;eassumption.
    + contradiction.
    + exact (lam _ _ eq_refl).
    + apply out. left. split;[assumption|do 4 eexists;reflexivity].
    + apply out. right. split;[assumption|do 5 eexists;reflexivity].
  - unfold room. cbn [width root]. split;[discriminate|]. split.
    + intros h e. specialize (un h e). lia.
    + intros h e. specialize (bi h e). lia.
Qed.

Lemma asked ds f : demand ds f -> still ds f.
Proof.
  intros [[one [us [M [m [i ->]]]]]|[two [us [M [l [r [i ->]]]]]]].
  - assert (shut : still ds (VConst (rec_name owner) us))
      by exact (opaque (proj1 one) (fun h => h)).
    assert (free : room ds (VConst (rec_name owner) us) 3).
    { split;[discriminate|]. cbn [root width]. split;intros;right;lia. }
    destruct (next M shut free) as [a x]. destruct (next m a x) as [b y].
    exact (proj1 (next i b y)).
  - assert (shut : still ds (VConst nameF us))
      by exact (opaque (rec_present two) (fun h => h)).
    assert (free : room ds (VConst nameF us) 4).
    { split;[discriminate|]. cbn [root width]. split;[discriminate|intros;right;lia]. }
    destruct (next M shut free) as [a x]. destruct (next l a x) as [b y].
    destruct (next r b y) as [c z]. exact (proj1 (next i c z)).
Qed.

Lemma packed ds vs P : entries ds Direct -> still ds (cons vs P).
Proof.
  intro one. assert (free : room ds (VConst maker vs) 1).
  { split;[discriminate|]. cbn [root width]. split;intros;right;lia. }
  exact (proj1 (next P (opaque (proj2 one) (fun h => h)) free)).
Qed.

Lemma chosen ds b vs : both ds -> still ds (atom b vs).
Proof.
  intro two. destruct b.
  - exact (opaque (first_present two) (fun h => h)).
  - exact (opaque (second_present two) (fun h => h)).
Qed.

Lemma single_demand ds us M m i : entries ds Direct -> demand ds (partial us M m i).
Proof. intro h. left. split;[exact h|now exists us,M,m,i]. Qed.
Lemma twin_demand ds us M l r i : both ds -> demand ds (binary us M l r i).
Proof. intro h. right. split;[exact h|now exists us,M,l,r,i]. Qed.

Lemma definition_unique ds n B C : body ds n B -> body ds n C -> B = C.
Proof.
  intros (c & e & get & _ & h & r) (d & v & got & _ & k & s).
  rewrite get in got. injection got as <-. congruence.
Qed.

Theorem unique ds x y : move ds x y -> forall z, move ds x z -> y = z.
Proof.
  induction 1 as [f g a step ih|f a b need step ih|A b a|n us B df cl|
    us M m i vs P one|us M l r i b vs two];intros z alt;inversion alt;subst;try reflexivity.
  all: try solve [f_equal;apply ih;assumption].
  all: try match goal with
    | h:move _ (VLam _ _) _ |- _ => inversion h
    | h:demand _ (VLam _ _) |- _ => destruct h as [[_ (?&?&?&?&q)]|[_ (?&?&?&?&?&q)]];discriminate
    | h:body _ _ _, g:body _ _ _ |- _ => rewrite (definition_unique h g);reflexivity
    | h:demand _ ?f, s:move _ ?f _ |- _ => exact (False_rect _ (asked h s))
    | h:entries _ Direct, s:move _ (partial _ _ _ _) _ |- _ =>
        exact (False_rect _ (asked (single_demand _ _ _ _ h) s))
    | h:both _, s:move _ (binary _ _ _ _ _) _ |- _ =>
        exact (False_rect _ (asked (twin_demand _ _ _ _ _ h) s))
    | h:entries _ Direct, s:move _ (cons _ _) _ |- _ =>
        exact (False_rect _ (packed h s))
    | h:both _, s:move _ (atom _ _) _ |- _ =>
        exact (False_rect _ (chosen h s))
    end.
  all: match goal with
    | h:label ?x = label ?y |- _ => destruct x,y;try reflexivity;discriminate
    end.
Qed.

Definition path ds := VRTClosure (move ds).

Theorem paths E U G ds x z : VWHRedS E U (rules ds) G x z <-> path ds x z.
Proof.
  split;induction 1 as [|w y _ ih step];try exact VRTC_rfl.
  - exact (VRTC_tail ih (proj1 (shape _ _ _ _ _ _) step)).
  - exact (VRTC_tail ih (proj2 (shape _ _ _ _ _ _) step)).
Qed.

Lemma normal E U G ds x : VWHNF E U (rules ds) G x <-> still ds x.
Proof. unfold VWHNF,still. setoid_rewrite (shape E U G ds). reflexivity. Qed.

Print Assumptions empty.
Print Assumptions opaque.
Print Assumptions space.
Print Assumptions next.
Print Assumptions asked.
Print Assumptions packed.
Print Assumptions chosen.
Print Assumptions single_demand.
Print Assumptions twin_demand.
Print Assumptions definition_unique.
Print Assumptions unique.
Print Assumptions paths.
Print Assumptions normal.
