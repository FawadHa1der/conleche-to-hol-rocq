(** The real index inference runs bound the entire stored dependent
    index telescope at every fitting parameter spine. This includes empty
    and uninhabited telescopes, and does not use the payload universe. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc TupleTower SourceContext SourceClaims
  SpecializedTelescopeDomains FlatConstructorInstall OpenCanonicalContext SourceVariableBindings CheckedUniverseDomains CheckedIndexSorts IndexOpening.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedIndexBounds.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceContext.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem checked:forall np ni e fvs leaf ps body ids tail s sorts,
  hasFvar e=false->bvarBound e=0->
  (forall rho,WellDenoted cval env phi rho e /\IsTy(interp cval env phi rho e))->
  openPisAtFvars(np+ni)e 0=Some(fvs,leaf)->
  InductiveBlocks.stripPis np e=Some(ps,body)->InductiveBlocks.stripPis ni body=Some(ids,tail)->
  checkStructFieldSortsI ops env true false s np(skipn np fvs)[]ni=ret sorts->forall rho values,
  HoleMonotonicity.SpineFit cval env phi rho ps values->
  TupleTowers.BoundS C M(Level_eval phi(CheckedIndexSorts.join sorts))
    (TupleTowers.teleOfFields C M H cval env phi(HoleMonotonicity.consList values rho)ids).
Proof.
  intros np ni e fvs leaf ps body ids tail s sorts hc hb ht ho hp hi hr rho values hfit.
  destruct(IndexOpening.split_open np e 0 ni fvs leaf ho)as[params[opened[indices[hparams[hindices he]]]]].
  assert(hlen:length params=np)by(exact(proj1(openPisAtFvars_vars _ _ _ _ _ hparams))).
  assert(hskip:skipn np fvs=indices).
  { rewrite he,skipn_app,hlen,Nat.sub_diag,skipn_all2 by lia;reflexivity. }
  assert(hps:FlatTelescopeAccessibility.readFields 0(map fvarTypeD params)=ps).
  { assert(hscope:Scoped 0 e)by(split;[pose proof(FlatConstructorInstallation.hasFvar_range e hc);lia|exact hb]).
    rewrite(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hparams hscope _ _ hp),SpecializedTelescopeDomains.closeFields_no_free;
      [reflexivity|apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hp);destruct hscope;lia]. }
  assert(hfit':HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0(map fvarTypeD params))values)
    by(rewrite hps;exact hfit).
  destruct(OpenCanonicalContext.parameters cval env phi np e params opened hc hb ht hparams rho values hfit')as[hframe hsat].
  pose proof(IndexOpening.domains np ni e fvs leaf ps body ids tail hc hb ho hp hi)as hdomains.
  rewrite hskip in hr,hdomains;rewrite <-hdomains.
  apply(CheckedUniverseDomains.opened_bound C M H env model phi ops infer sort ni opened np indices leaf hindices
    (SourceVariableBindings.ContextOf params)(HoleMonotonicity.consList values rho)(Level_eval phi(CheckedIndexSorts.join sorts))hframe hsat).
  destruct(CheckedIndexSorts.fields ops env s np indices ni sorts hr)as[hslen hchecks].
  intros j fv hj;assert(hj':j<ni).
  { pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ hindices))as hl;rewrite <-hl;apply nth_error_Some;rewrite hj;discriminate. }
  assert(hu:nth_error sorts j=Some(nth j sorts LZero))by(apply nth_error_nth';lia).
  destruct(hchecks j _ hu)as[fv'[ty[hfv[hinf hsort]]]];rewrite hj in hfv;inversion hfv;subst fv'.
  exists ty,(nth j sorts LZero);split;[exact hinf|split;[exact hsort|apply(CheckedIndexSorts.join_bound _ _ _ hu)]].
Qed.
Lemma bound_zero:forall n(t:@TupleTowers.TeleS V n),TupleTowers.BoundS C M 0 t->TupleTowers.PropS C M t.
Proof.
  intros n t;induction t;intros h;[exact I|destruct h as[ha hb];split;[exact ha|intros x hx;exact(H0 x(hb x hx))]].
Qed.
End Bounds.
End CheckedIndexBounds.
Print Assumptions CheckedIndexBounds.checked.
