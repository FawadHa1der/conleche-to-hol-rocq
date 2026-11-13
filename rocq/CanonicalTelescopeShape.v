(** Canonical placeholder substitution preserves the number of raw Pi
    binders. A stored canonical telescope therefore supplies the raw
    parameter/field telescope shape without inversion of semantic Pi values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenTyping FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalTelescopeShape.
Import BlockInstallation BlockPositivity OpenTyping.
Fixpoint depth(e:Expr):nat:=match e with EForall _ body=>S(depth body)|_=>0 end.
Lemma instantiated:forall e i ty k,depth(instantiate1 e(EFVar i ty)k)=depth e.
Proof.
  induction e;intros i ty k;cbn[instantiate1 inst depth];try reflexivity.
  - destruct(n =? k);[reflexivity|destruct(k <? n);reflexivity].
  - rewrite IHe2;reflexivity.
Qed.
Lemma closed:forall e d k,depth(closeN d k e)=depth e.
Proof. induction e;intros;cbn[closeN depth];try reflexivity;rewrite IHe2;reflexivity. Qed.
Lemma canonical_image:forall names us np c levels e,nestCanonSub names us np c levels=Some e->depth e=0.
Proof.
  intros names us np c levels e run;unfold nestCanonSub in run.
  destruct(InductiveBlocks.levelListEq levels us);try discriminate.
  destruct(InductiveBlocks.findNameIdx names c);inversion run;reflexivity.
Qed.
Lemma apps:forall e names us np,depth(replaceApps(nestCanonSub names us np)0 np e)=depth e.
Proof.
  induction e;intros names us np;cbn[replaceApps depth];try reflexivity.
  - destruct(appHole(nestCanonSub names us np)0 np(EConst n l))as[h|]eqn:found;[|reflexivity].
    unfold appHole in found;destruct(phApp 0(EConst n l)np)as[[c levels]|];try discriminate.
    cbn[optionBind fst snd]in found;exact(canonical_image _ _ _ _ _ _ found).
  - destruct(appHole(nestCanonSub names us np)0 np(EApp e1 e2))as[h|]eqn:found;[|reflexivity].
    unfold appHole in found;destruct(phApp 0(EApp e1 e2)np)as[[c levels]|];try discriminate.
    cbn[optionBind fst snd]in found;exact(canonical_image _ _ _ _ _ _ found).
  - rewrite IHe2;reflexivity.
Qed.
Lemma specialized:forall args e out,Forall(fun a=>exists i ty,a=EFVar i ty)args->instPisWith args e=Some out->
  depth e=length args+depth out.
Proof.
  induction args;intros e out variables run;cbn[instPisWith]in run.
  - inversion run;reflexivity.
  - inversion variables as[|? ? [i[ty same]] rest];subst a.
    destruct e;try discriminate;cbn[depth length].
    pose proof(IHargs _ _ rest run)as count;rewrite instantiated in count;lia.
Qed.
Lemma stripped:forall n e,n<=depth e->exists fields tail,InductiveBlocks.stripPis n e=Some(fields,tail).
Proof.
  induction n;intros e enough;[exists [],e;reflexivity|].
  destruct e;cbn[depth]in enough;try lia.
  destruct(IHn e2 ltac:(lia))as[fs[tail strip]];exists(e1::fs),tail;cbn[InductiveBlocks.stripPis];rewrite strip;reflexivity.
Qed.
Lemma strip_depth:forall n e fields tail,InductiveBlocks.stripPis n e=Some(fields,tail)->depth e=n+depth tail.
Proof.
  induction n;intros e fields tail run;cbn[InductiveBlocks.stripPis]in run.
  - inversion run;reflexivity.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[fs z]|]eqn:rest;try discriminate.
    inversion run;subst;cbn[depth];rewrite(IHn _ _ _ rest);lia.
Qed.
Lemma telescope:forall fields tail,depth(InductiveBlocks.mkPis fields tail)=length fields+depth tail.
Proof. induction fields;intros;cbn[InductiveBlocks.mkPis depth length];[reflexivity|rewrite IHfields;lia]. Qed.
Theorem checked:forall names us np e crest d fields tail,
  nestCanonCrest names us np e=Some crest->readAt d crest=InductiveBlocks.mkPis fields tail->
  exists params body raw leaf,
    InductiveBlocks.stripPis np e=Some(params,body) /\
    InductiveBlocks.stripPis(length fields)body=Some(raw,leaf).
Proof.
  intros names us np e crest d fields tail run reading;unfold nestCanonCrest in run.
  destruct(instPisWith(nestPhs np)e)as[out|]eqn:instantiatedRun;try discriminate;inversion run;subst crest.
  assert(variables:Forall(fun a=>exists i ty,a=EFVar i ty)(nestPhs np)).
  { unfold nestPhs;apply Forall_forall;intros a member;apply in_map_iff in member as[i[<- inside]];eauto. }
  pose proof(specialized _ _ _ variables instantiatedRun)as count;unfold nestPhs in count;rewrite length_map,length_seq in count.
  pose proof(f_equal depth reading)as canonical;unfold readAt in canonical;rewrite closed,apps,telescope in canonical.
  destruct(stripped np e ltac:(lia))as[params[body strippedParams]].
  pose proof(strip_depth _ _ _ _ strippedParams)as remaining.
  destruct(stripped(length fields)body ltac:(lia))as[raw[leaf strippedFields]].
  exists params,body,raw,leaf;auto.
Qed.
End CanonicalTelescopeShape.
Print Assumptions CanonicalTelescopeShape.checked.
