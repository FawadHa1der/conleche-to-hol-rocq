(** Opening the checked number of Pi binders preserves a named leaf
    head and its argument count. This connects K53's closed major with
    the very leaf consumed by ihParts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module CallHeadOpening.
Import BlockInstallation BlockRecursors.
Lemma instantiate_apps:forall xs f v k,
  instantiate1(mkAppN f xs)v k=mkAppN(instantiate1 f v k)(map(fun a=>instantiate1 a v k)xs).
Proof. induction xs;intros;[reflexivity|cbn[mkAppN map];apply IHxs]. Qed.
Lemma instantiate_head:forall e n us,getAppFn e=EConst n us->forall v k,
  getAppFn(instantiate1 e v k)=EConst n us /\
  length(getAppArgs(instantiate1 e v k))=length(getAppArgs e).
Proof.
  intros e n us head v k;rewrite <-(mkAppN_getApp e)at 1 2;rewrite !instantiate_apps,head.
  cbn[instantiate1];rewrite ReplacementSpines.getAppFn_apps,ReplacementSpines.getAppArgs_apps.
  cbn[getAppFn getAppArgs List.app];rewrite length_map;split;reflexivity.
Qed.
Fixpoint Tail(n:nat)(e:Expr)(name:Name)(us:list Level)(arity:nat):Prop:=
  match n with
  |0=>getAppFn e=EConst name us /\length(getAppArgs e)=arity
  |S n=>match e with EForall _ body=>Tail n body name us arity|_=>False end
  end.
Lemma strip_tail:forall n e tele leaf,InductiveBlocks.stripPis n e=Some(tele,leaf)->
  forall name us,getAppFn leaf=EConst name us->Tail n e name us(length(getAppArgs leaf)).
Proof.
  induction n;intros e tele leaf run name us head.
  - cbn[InductiveBlocks.stripPis]in run;inversion run;subst;split;[exact head|reflexivity].
  - destruct e;try discriminate;cbn[InductiveBlocks.stripPis]in run.
    destruct(InductiveBlocks.stripPis n e2)as[[ds last]|]eqn:rest;try discriminate.
    inversion run;subst;cbn[Tail];eapply IHn;eassumption.
Qed.
Lemma instantiate_tail:forall n e name us arity,Tail n e name us arity->forall v k,
  Tail n(instantiate1 e v k)name us arity.
Proof.
  induction n;intros e name us arity tail v k.
  - destruct tail as[head count];destruct(instantiate_head e name us head v k)as[head' count'];split;[exact head'|congruence].
  - destruct e;try contradiction;cbn[instantiate1 Tail];eapply IHn;exact tail.
Qed.
Lemma opened_tail:forall n e D vs leaf,openPisAtFvars n e D=Some(vs,leaf)->
  forall name us arity,Tail n e name us arity->getAppFn leaf=EConst name us /\length(getAppArgs leaf)=arity.
Proof.
  induction n;intros e D vs leaf run name us arity tail.
  - cbn[openPisAtFvars]in run;inversion run;subst;exact tail.
  - destruct e;try discriminate;cbn[openPisAtFvars]in run.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar D e1)0)(S D))as[[ws last]|]eqn:rest;try discriminate.
    inversion run;subst;apply(IHn _ _ _ _ rest);apply instantiate_tail;exact tail.
Qed.
Theorem checked:forall n e tele raw D vs leaf name us,
  InductiveBlocks.stripPis n e=Some(tele,raw)->getAppFn raw=EConst name us->
  openPisAtFvars n e D=Some(vs,leaf)->
  getAppFn leaf=EConst name us /\length(getAppArgs leaf)=length(getAppArgs raw).
Proof. intros;eapply opened_tail;[eassumption|eapply strip_tail;eassumption]. Qed.
End CallHeadOpening.
Print Assumptions CallHeadOpening.checked.
