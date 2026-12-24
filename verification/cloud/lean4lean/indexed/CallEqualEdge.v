(** Successful checked paths may interleave arbitrary local programs
    and calls with unrelated names and signatures. A successful
    endpoint inference transports the same painted type across each
    edge. This section requires no global history certificate. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require Import PrefixMatchAlias.
From Joint Require ReferenceInfer ReferencePublic BottomRaw BottomRawInfer BottomCompare
  CrossBase ShapeBase AtomView BottomSelfRaw BottomCheck BottomInfer AtomCost BottomCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import AtomCost BottomCost.
From Joint Require CallEqualRaw AtomProof.
From Joint Require Import ReferencePublic.

From Joint Require CallEqualCost BottomRawChain BottomRawChecked BottomRawBound.
From LeanPort Require Import SemanticModel.

Inductive item (env:environment) : expr -> Prop :=
| program (t:tm Arrows.tree) : item env (body t)
| named n s a b value t :
  find_decl n env=Some (entry s n [] (paint (arr a b)) value) ->
  item env (call n t).

Lemma syntactic env x y : item env x -> item env y ->
  core_alpha_eq x y=true -> x=y.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 x y) as [[|] rem] eqn:e;[|discriminate].
  apply core_alpha_sound in e. intros left right _.
  destruct left as [t|n s a b value t hit],right as [u|m r c d v u hit'].
  - now apply BottomRawChain.syntactic.
  - destruct t as [i|a t|t x];try discriminate. destruct t;discriminate.
  - destruct u as [i|a' u|u x];try discriminate. destruct u;discriminate.
  - unfold call,ReferenceInfer.ref in *.
    cbn [expr_eqb list_eqb] in e. rewrite !andb_true_iff in e.
    destruct e as [[eq _] rest]. apply name_eqb_eq in eq.
    now rewrite eq,(@BottomRawChain.syntactic t u rest).
Qed.

Section Environment.
Variable env:environment.
Variable G:list Arrows.tree.
Definition reads t f a := infer f env [] (ctx G) t=Accept (paint a).
Definition check t u f := check_defeq f env [] (ctx G) t u.

Lemma measured t : item env t -> exists s, CallEqualCost.observed env (ctx G) t s.
Proof.
  intros [x|n s a b value x hit].
  - exists (analyze G x). apply CallEqualCost.local.
  - exists (sample_at a b G x). exact (@CallEqualCost.named env n s a b value G x hit).
Qed.

Lemma principal t f T : item env t -> infer f env [] (ctx G) t=Accept T ->
  exists a, T=paint a /\ CallEqualRaw.known env (ctx G) t a /\ reads t (S f) a.
Proof.
  intro m. destruct (measured m) as [[k [a|e]] [run valid]];rewrite run;
    cbn [fst snd outcome];destruct (Nat.leb_spec (S k) f);try discriminate.
  intro eq. injection eq as <-. exists a. split;[reflexivity|].
  split;[now apply valid|]. unfold reads. rewrite run. cbn [fst snd].
  now rewrite (proj2 (Nat.leb_le (S k) (S f)) ltac:(lia)).
Qed.

Lemma improve t f a : item env t -> reads t f a ->
  CallEqualRaw.known env (ctx G) t a /\ reads t (S f) a.
Proof.
  intros m h. destruct (@principal t f _ m h) as [b [same [[su [one [l r]]] k]]].
  unfold CallEqualRaw.known,reads in *. rewrite same. auto.
Qed.

Lemma initial t u f : item env t -> check t u f=Accept tt -> exists a, reads t f a.
Proof.
  intro m. unfold check,check_defeq.
  destruct (infer f env [] (ctx G) t) as [A| |] eqn:h;try discriminate.
  destruct (@principal t f A m h) as [a [-> _]]. intro. now exists a.
Qed.

Lemma ordinary t u f a : item env t -> item env u ->
  reads t f a -> reads u f a ->
  (forall rec n, core_alpha_eq t u=false ->
      core_quick rec n (ctx G) t u=Accept None) ->
  defeq f env [] (ctx G) t u=Accept true ->
  BottomRawChain.via a f t u.
Proof.
  intros mt mu l r quick run. apply BottomRawChain.open_via.
  rewrite (@CallEqualRaw.raw env _ f _ _ _ _
    (proj1 (improve mt l)) (proj1 (improve mu r)) quick) in run.
  unfold CallEqualRaw.answer,CallEqualRaw.fee in run.
  destruct (core_alpha_eq t u) eqn:fast.
  - destruct (Nat.leb_spec 1 f);[|discriminate].
    right;left. split;[exact (syntactic mt mu fast)|auto].
  - destruct (Nat.leb_spec (BottomSelfRaw.fee a a) f);[now left|discriminate].
Qed.

Lemma enter t u f a : item env t -> item env u ->
  reads t f a -> reads u f a -> defeq f env [] (ctx G) t u=Accept true ->
  BottomRawChain.via a f t u.
Proof.
  intros mt mu l r yes.
  destruct mt as [p|n s x y value p hit].
  - destruct mu as [q|m style c d v q hit'].
    + pose proof (proj1 (@BottomRawChecked.improve env G p f a l)) as typ.
      pose proof (proj1 (@BottomRawChecked.improve env G q f a r)) as tyq.
      rewrite (@BottomRaw.public env G p q a f typ tyq) in yes.
      apply BottomRawChain.enter. destruct (Nat.leb_spec (BottomRaw.price p q a) f);
        [assumption|discriminate].
    + apply ordinary;[constructor|econstructor;exact hit'|exact l|exact r| |exact yes].
      intros rec k miss. unfold core_quick. rewrite miss. destruct p;reflexivity.
  - apply ordinary;[econstructor;exact hit|exact mu|exact l|exact r| |exact yes].
    intros rec k miss. unfold core_quick. rewrite miss. reflexivity.
Qed.

Lemma advance t u f a : item env t -> item env u ->
  reads t f a -> check t u f=Accept tt ->
  reads u f a /\ BottomCompare.bill a a<=f /\ BottomRawChain.via a f t u.
Proof.
  intros mt mu read. unfold check,check_defeq. rewrite read.
  destruct (infer f env [] (ctx G) u) as [A| |] eqn:h;try discriminate.
  destruct (@principal u f A mu h) as [b [-> _]].
  cbn [Syntax.bind]. intro run.
  assert (same : paint b=paint a).
  { pose proof run as test. rewrite BottomCheck.conversion in test.
    destruct (BottomCompare.bill a b<=?f);[|discriminate].
    destruct (BottomCompare.same a b) eqn:eq;[|discriminate].
    apply BottomCompare.agrees in eq. symmetry. now apply BottomView.paints. }
  rewrite same in h,run. split;[exact h|].
  rewrite BottomCheck.conversion in run.
  destruct (Nat.leb_spec (BottomCompare.bill a a) f);[|discriminate].
  split;[assumption|]. rewrite (proj2 (BottomCompare.agrees a a) eq_refl) in run.
  cbn [Syntax.bind require] in run.
  apply enter;try assumption. destruct (defeq f env [] (ctx G) t u) as [[|]| |];try discriminate.
  reflexivity.
Qed.

End Environment.

Print Assumptions syntactic.
Print Assumptions principal.
Print Assumptions improve.
Print Assumptions enter.
Print Assumptions advance.
