(** Raw proof irrelevance for calls at arbitrary arrow signatures.
    The unchecked branch can ignore an ill-typed argument. The
    checked decision has separate typing and type comparison stages. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require Import PrefixMatchAlias.
From Joint Require ReferenceInfer ReferencePublic BottomRaw BottomRawInfer BottomCompare
  CrossBase ShapeBase AtomView BottomSelfRaw BottomCheck BottomInfer AtomCost BottomCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition known env g t b :=
  core_supported env t=true /\ core_is_true t=false /\
  (BottomRawInfer.bare env 0 g t=Accept (paint b) \/
   BottomRawInfer.bare env 0 g t=Decline OutOfFuel) /\
  forall n, BottomRawInfer.bare env (S n) g t=Accept (paint b).

Lemma local env G t a : typed (compatible bit) G t a ->
  known env (ctx G) (body t) a.
Proof.
  intro ty. split;[apply BottomRawInfer.support|].
  split;[destruct t;reflexivity|]. split.
  - now apply BottomRawInfer.boundary.
  - intro n. now apply BottomRawInfer.unguarded.
Qed.

Lemma call env n s a b value g arg :
  find_decl n env=Some (entry s n [] (paint (arr a b)) value) ->
  core_supported env arg=true ->
  known env g (EApp (EConst n []) arg) b.
Proof.
  intros hit supported. split;[exact supported|]. split;[reflexivity|].
  unfold BottomRawInfer.bare. split.
  - right. cbn [infer_step]. unfold get_constant. rewrite hit. destruct s;reflexivity.
  - intro f.
    pose proof (@ReferenceInfer.lookup env n s _ value (S f) g false hit) as e.
    unfold ReferenceInfer.ref in e. cbn [infer_step] in e |- *. rewrite e.
    cbn [Syntax.bind paint]. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    unfold instantiate. now rewrite BottomView.subst.
Qed.

Definition fee t u b c :=
  if core_alpha_eq t u then 1 else BottomSelfRaw.fee b c.

Definition answer f t u b c :=
  if fee t u b c<=?f then Accept (core_alpha_eq t u || BottomCompare.same b c)
  else Decline OutOfFuel.

Theorem raw env g f t u b c :
  known env g t b -> known env g u c ->
  (forall rec n, core_alpha_eq t u=false -> core_quick rec n g t u=Accept None) ->
  defeq f env [] g t u=answer f t u b c.
Proof.
  intros [st [_ [lo first]]] [su [ordinary [_ second]]] quick.
  unfold answer,fee. destruct (core_alpha_eq t u) eqn:alpha.
  - destruct f;[reflexivity|]. unfold defeq. rewrite st,su. cbn [andb].
    rewrite CrossBase.head_step_eq. unfold defeq_step,core_quick. cbv zeta.
    now rewrite alpha.
  - cbn [orb]. apply BottomSelfRaw.raw;[assumption|assumption| | | | |].
    + intros rec n. exact (quick rec n eq_refl).
    + intro rec. unfold core_true_shortcut. now rewrite ordinary.
    + destruct lo;[right|left];assumption.
    + exact first.
    + exact second.
Qed.

Theorem left env g f fn arg b u c :
  known env g (EApp fn arg) b -> known env g u c ->
  defeq f env [] g (EApp fn arg) u=answer f (EApp fn arg) u b c.
Proof.
  intros lt rt. apply raw;[assumption|assumption|].
  intros rec n miss. unfold core_quick. now rewrite miss.
Qed.

Theorem right env g f fn arg b u c :
  known env g u c -> known env g (EApp fn arg) b ->
  defeq f env [] g u (EApp fn arg)=answer f u (EApp fn arg) c b.
Proof.
  intros lt rt. apply raw;[assumption|assumption|].
  intros rec n miss. unfold core_quick. rewrite miss. destruct u;reflexivity.
Qed.

Section Call.
Variables (env:environment) (n:name) (s:style) (a b:Arrows.tree) (value:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a b)) value).

Lemma named G t : known env (ctx G) (ReferencePublic.call n t) b.
Proof. exact (@call env n s a b value (ctx G) _ hit (BottomRawInfer.support env t)). Qed.

Theorem calls m mode c d value' G t u f :
  find_decl m env=Some (entry mode m [] (paint (arr c d)) value') ->
  defeq f env [] (ctx G) (ReferencePublic.call n t) (ReferencePublic.call m u)=
  answer f (ReferencePublic.call n t) (ReferencePublic.call m u) b d.
Proof.
  intro hit'. apply left;[apply named|].
  exact (@call env m mode c d value' (ctx G) _ hit' (BottomRawInfer.support env u)).
Qed.

Theorem forward G t u c f : typed (compatible bit) G u c ->
  defeq f env [] (ctx G) (ReferencePublic.call n t) (body u)=
  answer f (ReferencePublic.call n t) (body u) b c.
Proof. intro ty. apply left;[apply named|now apply local]. Qed.

Theorem backward G t u c f : typed (compatible bit) G u c ->
  defeq f env [] (ctx G) (body u) (ReferencePublic.call n t)=
  answer f (body u) (ReferencePublic.call n t) c b.
Proof. intro ty. apply right;[now apply local|apply named]. Qed.

End Call.

Print Assumptions local.
Print Assumptions call.
Print Assumptions raw.
Print Assumptions left.
Print Assumptions right.
Print Assumptions named.
Print Assumptions calls.
Print Assumptions forward.
Print Assumptions backward.
