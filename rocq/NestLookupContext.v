(** Pointwise lookup replacement in nested-positivity contexts. All other
    fields are retained, so no equality of functions is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockLookupCongruence.
Import ListNotations.
Unset Implicit Arguments.
Module NestLookupContext.
Import BlockInstallation BlockPositivity.
Definition withFind ctx find:=mkNestCtx(ctxNames ctx)(ctxLps ctx)(ctxNumParams ctx)
  (ctxNumIndices ctx)(ctxParams ctx)(ctxSort ctx)find.
Lemma binds:forall A B(x y:Result A)(k l:A->Result B),x=y->(forall a,k a=l a)->bind x k=bind y l.
Proof. intros A B x y k l he hk;subst y;destruct x;[reflexivity|apply hk]. Qed.
Lemma option_maps:forall A B(f g:A->option B),(forall a,f a=g a)->forall xs,optionMapM f xs=optionMapM g xs.
Proof.
  intros A B f g hf xs;induction xs;cbn[optionMapM];[reflexivity|rewrite hf,IHxs;reflexivity].
Qed.
Lemma image:forall ctx f g prog,nestHoleImg(withFind ctx f)prog=nestHoleImg(withFind ctx g)prog.
Proof.
  intros ctx f g prog;induction prog;cbn[nestHoleImg withFind hiAt ctxNumParams ctxNames ctxLps ctxParams];[reflexivity|rewrite IHprog;reflexivity].
Qed.
Lemma normal:forall ctx f g prog hi us ds cv nds cur,
  nestCtorNf(withFind ctx f)prog hi us ds cv nds cur=nestCtorNf(withFind ctx g)prog hi us ds cv nds cur.
Proof. intros;unfold nestCtorNf;rewrite(image ctx f g);reflexivity. Qed.
Section Lookup.
Variables(ctx:NestCtx)(f g:Name->option ConstantInfo).
Hypothesis lookup:forall n,f n=g n.
Theorem container:forall c,nestContainer(withFind ctx f)c=nestContainer(withFind ctx g)c.
Proof. intro;apply BlockLookupCongruence.container;exact lookup. Qed.
Theorem instantiate:forall hi key,nestInstType(withFind ctx f)hi key=nestInstType(withFind ctx g)hi key.
Proof. intros;unfold nestInstType;cbn[withFind ctxFind ctxNames ctxNumParams ctxSort];rewrite lookup;reflexivity. Qed.
Theorem constructors:forall np cs,nestGroupCtors(withFind ctx f)np cs=nestGroupCtors(withFind ctx g)np cs.
Proof. intros np cs;induction cs;cbn[nestGroupCtors];[reflexivity|rewrite container,IHcs;reflexivity]. Qed.
Theorem block:forall c,nestBlockOf(withFind ctx f)c=nestBlockOf(withFind ctx g)c.
Proof. intro;unfold nestBlockOf;cbn[withFind ctxFind];rewrite lookup;reflexivity. Qed.
Theorem mates:forall c,nestFrameMates(withFind ctx f)c=nestFrameMates(withFind ctx g)c.
Proof. intro;unfold nestFrameMates;rewrite block;reflexivity. Qed.
Theorem arity:forall c,nestArity(withFind ctx f)c=nestArity(withFind ctx g)c.
Proof. intro;unfold nestArity;cbn[withFind ctxFind];rewrite lookup;reflexivity. Qed.
Theorem grow:forall hi us ds cs grp,nestGrowGroup(withFind ctx f)hi us ds cs grp=nestGrowGroup(withFind ctx g)hi us ds cs grp.
Proof.
  intros hi us ds cs;induction cs;intro grp;cbn[nestGrowGroup];[reflexivity|].
  apply binds;[apply instantiate|intro;apply IHcs].
Qed.
Theorem holes:nestHoles(withFind ctx f)=nestHoles(withFind ctx g).
Proof.
  unfold nestHoles;cbn[withFind ctxNames ctxParams ctxNumParams ctxFind];apply option_maps;intro;rewrite lookup;reflexivity.
Qed.
End Lookup.
End NestLookupContext.
Print Assumptions NestLookupContext.holes.
