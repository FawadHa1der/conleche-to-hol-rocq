(** A successfully rewritten constructor crest reads as the original
    stored declaration body specialized at the actual parameter values.
    Canonical placeholder frames disappear from the conclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  BlockPositivity OpenTyping HoleMono CtorReturn ReplacementReading FreeReplacementReading
  CrestReading FormerReplacementReading ParameterReading.
Import ListNotations.
Unset Implicit Arguments.
Module DeclaredConstructorReading.
Import BlockInstallation BlockPositivity OpenTyping WholeApplicationReading FreeVariableReplacementReading.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module CR:=ConstructorReturnReading.
Module FR:=FormerReplacementReading.
Module PR:=ParameterTelescopeReading.
Lemma closeN_no_free:forall e,fvarRange e=0->forall d k,closeN d k e=e.
Proof.
  induction e;intros hf d k;simpl in hf|-*;try reflexivity;try lia.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - rewrite IHe by exact hf;reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma interp_range_ext:forall e k,bvarBound e<=k->forall rho rho',
  (forall i,i<k->rho i=rho' i)->interp cval env phi rho e=interp cval env phi rho' e.
Proof.
  induction e;intros k hb rho rho' hr;cbn[interp];try reflexivity;simpl in hb.
  - apply hr;lia.
  - rewrite(IHe1 k ltac:(lia)rho rho' hr),(IHe2 k ltac:(lia)rho rho' hr);reflexivity.
  - rewrite(IHe1 k ltac:(lia)rho rho' hr);apply lamV_congr;intros x hx;apply(IHe2(S k));[lia|].
    intros[|i]hi;[reflexivity|apply hr;lia].
  - rewrite(IHe1 k ltac:(lia)rho rho' hr);apply piV_congr;intros x hx;apply(IHe2(S k));[lia|].
    intros[|i]hi;[reflexivity|apply hr;lia].
  - rewrite(IHe2 k ltac:(lia)rho rho' hr);apply(IHe3(S k));[lia|].
    intros[|i]hi;[reflexivity|apply hr;lia].
  - rewrite(IHe k hb rho rho' hr);reflexivity.
Qed.
Lemma nestPhs_values:forall n d rho,
  map(fun a=>interp cval env phi rho(readAt d a))(nestPhs n)=placeholderValues d 0 n rho.
Proof.
  intros n d rho;unfold nestPhs;rewrite map_map,FR.placeholderValues_seq;reflexivity.
Qed.
Theorem nestCrest_declared_read:forall names us ds holes cty crest pds body dt target,
  length names=length holes->FR.FormerApplications cval env phi names us ds holes dt target->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  B.stripPis(length ds)cty=Some(pds,body)->nestCrest names us ds holes cty=Some crest ->
  interp cval env phi target(readAt dt crest)=
  interp cval env phi(HM.consList(map(fun a=>interp cval env phi target(readAt dt a))ds)target)body.
Proof.
  intros names us ds holes cty crest pds body dt target hlen hl hc hf hb hs hr.
  destruct(FR.nestCrest_former_read cval env phi names us ds holes cty crest dt target hlen hl hc ltac:(lia)hb hr)as[tail[ht he]].
  rewrite he;clear he;pose proof(PR.instPisWith_read cval env phi(nestPhs(length ds))cty tail pds body(length(ds++holes)))as hp.
  assert(hph:length(nestPhs(length ds))=length ds)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  specialize(hp(ConstructorCrestReading.nestPhs_scoped(length ds)(length(ds++holes))ltac:(rewrite length_app;lia))ltac:(lia)hb ltac:(rewrite hph;exact hs)ht).
  rewrite hp,nestPhs_values,FR.placeholderValues_images,hph.
  destruct(PR.stripPis_bounds(length ds)cty pds body hs 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
  rewrite(closeN_no_free body ltac:(lia));apply(interp_range_ext body(length ds));[lia|].
  intros i hi;apply CR.consList_low;rewrite length_map;exact hi.
Qed.
End Reading.
End DeclaredConstructorReading.
Print Assumptions DeclaredConstructorReading.nestCrest_declared_read.
