(** Pure container and recursor-class readers depend extensionally on
    their lookup functions. No functional-extensionality axiom is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module BlockLookupCongruence.
Import BlockInstallation BlockPositivity BlockRecursors.
Lemma options:forall A B(x y:option A)(f g:A->option B),x=y->(forall a,f a=g a)->optionBind x f=optionBind y g.
Proof. intros A B x y f g he hf;subst y;destruct x;[apply hf|reflexivity]. Qed.
Lemma filter_map:forall A B(f g:A->option B), (forall a,f a=g a)->forall xs,filterMap f xs=filterMap g xs.
Proof. intros A B f g he xs;induction xs as[|x xs ih];[reflexivity|];cbn[filterMap];rewrite he,ih;reflexivity. Qed.
Theorem container:forall ctx ctx',(forall n,ctxFind ctx n=ctxFind ctx' n)->forall c,nestContainer ctx c=nestContainer ctx' c.
Proof.
  intros ctx ctx' he c;unfold nestContainer;rewrite he;destruct(ctxFind ctx' c)as[ci|];[destruct ci|];try reflexivity.
  erewrite filter_map;[reflexivity|intro n;rewrite he;reflexivity].
Qed.
Theorem slots:forall f g,(forall n,f n=g n)->forall np n motPos d e,
  classReadSlots f np n motPos d e=classReadSlots g np n motPos d e.
Proof.
  intros f g he np n;induction n as[|n ih];intros motPos d e;[reflexivity|].
  destruct e;cbn[classReadSlots];try reflexivity.
  apply options;[|intro slot;apply options;[apply ih|intro;reflexivity]].
  destruct(piResult e1);try reflexivity.
  apply options;[reflexivity|intro mdom;destruct(getAppFn mdom);try reflexivity;rewrite he;reflexivity].
Qed.
Theorem reader:forall f g,(forall n,f n=g n)->forall np recs,classRead np f recs=classRead np g recs.
Proof.
  intros f g he np recs;unfold classRead.
  apply options;[reflexivity|intro rc];apply options;[reflexivity|intro q].
  apply options;[apply slots;exact he|intro;reflexivity].
Qed.
End BlockLookupCongruence.
Print Assumptions BlockLookupCongruence.container.
Print Assumptions BlockLookupCongruence.reader.
