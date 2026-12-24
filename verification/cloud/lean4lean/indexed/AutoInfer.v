(** A single computed filter subsumes all manual choices throughout
    inference. The comparison can also be strengthened independently. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory.
From Joint Require Import CallReader ArrowMachine PrefixMatch PrefixMatchBridge
  PrefixMatchStream BodyCalc ConvertSweep ConvertGrade Expose ExposeTyping
  RunHeadReflect RunHeadGate AutoGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma best p k ds ps g t u :
  view p k ds ps g t = Some u -> view (maximal ds) k ds ps g t = Some u.
Proof.
  intro h. destruct (view_method h) as (v & -> & a & r & _).
  pose proof (proj2 (optimal ds v) (ex_intro _ p a)) as hit.
  unfold view,gate. now rewrite hit,stable,r.
Qed.

Section More.
Context (p:name -> bool) (k:nat) (ds:environment) (ps:list name)
  (a b:expr -> expr -> bool) (le:forall x y, a x y = true -> b x y = true).
Let lhs := derive p k ds ps a.
Let rhs := derive (maximal ds) k ds ps b.

Lemma via g e y : (forall t, lhs g e = Some t -> rhs g e = Some t) ->
  view p k ds ps g (lhs g e) = Some y ->
  view (maximal ds) k ds ps g (rhs g e) = Some y.
Proof.
  intros sub h. destruct (view_method h) as (t & i & _).
  rewrite (sub _ i), <- i. exact (best h).
Qed.

Theorem upgrade e : forall g t, lhs g e = Some t -> rhs g e = Some t.
Proof.
  unfold lhs,rhs. induction e; intros g t h; cbn [derive] in *;
    try solve [exact (@extend_grade a b ds ps _ le _ _ h)].
  - destruct (view _ _ _ _ g _) as [[| | | | | | |nm bi dom cod| | | |]|] eqn:f; try discriminate.
    destruct (derive _ _ _ _ _ g e2) as [u|] eqn:x;[|discriminate].
    destruct (a dom u) eqn:c;[|discriminate].
    pose proof (via (IHe1 g) f) as hf. unfold rhs in hf. now rewrite hf,(IHe2 _ _ x),(le c).
  - destruct (view _ _ _ _ g _) as [[]|] eqn:f;try discriminate.
    destruct (derive _ _ _ _ _ _ e2) as [u|] eqn:x;[|discriminate].
    pose proof (via (IHe1 g) f) as hf. unfold rhs in hf. now rewrite hf,(IHe2 _ _ x).
  - destruct (view _ _ _ _ g _) as [[]|] eqn:f;try discriminate.
    destruct (view _ _ _ _ (push_binding _ _ _) _) as [[]|] eqn:x;try discriminate.
    pose proof (via (IHe1 g) f) as hf. pose proof (via (IHe2 _) x) as hx.
    unfold rhs in hf,hx. now rewrite hf,hx.
Qed.
End More.

Theorem maximal_iff k ds ps cmp g e t :
  derive (maximal ds) k ds ps cmp g e = Some t <->
  exists p, derive p k ds ps cmp g e = Some t.
Proof.
  split; [intro h;eauto|]. intros [p h]. exact (upgrade (fun _ _ x => x) h).
Qed.

Definition synth k ds ps := derive (maximal ds) (S k) ds ps core_alpha_eq.

Lemma to_meet k ds ps g e t : synth k ds ps g e = Some t ->
  derive (maximal ds) (S k) ds ps (meet 0 ds ps) g e = Some t.
Proof.
  apply upgrade. intros x y h. apply direct. unfold core_alpha_eq in h.
  destruct (core_alpha 256 x y) as [[] rem] eqn:p; [|discriminate].
  exact (@core_alpha_sound x 256 y rem p).
Qed.

Theorem typed k ds tr E ps g G e t :
  chunks ds -> certified ds tr E -> context ps (bound_context g) = Some G ->
  VCtxWF E (length ps) G -> synth k ds ps g e = Some t ->
  infer (S (S k)) ds ps g e = Accept t /\ judgement (ps:=ps) (E:=E) g G e t.
Proof.
  intros formed state ctx wf h. split;[exact (Expose.fast h)|].
  exact (ExposeTyping.typed formed state ctx wf (to_meet h)).
Qed.

Print Assumptions best.
Print Assumptions via.
Print Assumptions upgrade.
Print Assumptions maximal_iff.
Print Assumptions to_meet.
Print Assumptions typed.
