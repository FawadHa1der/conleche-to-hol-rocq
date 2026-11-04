(** Fit the actual generated RHS telescope after recursor installation.
    The prefix resolves in the constructor model by its executed recursor
    type check; field domains resolve in the former model. Their already
    established readings are transported through genuine model growth. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts OpenTyping HoleMono FlatTeleAcc
  GeneratedMinorResolution MinorDeclarationSupport GeneratedRecursorLevels ResolvedBlockValues GrowingReading EnvironmentGrowth
  NormalTelescopeDomains GrowingMinorTypeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRuleDomains.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Lemma abstract_same:forall e env i c d k,
  constsResolve env(closeN d k(abstract1 e i c))=constsResolve env(readAt 0 e).
Proof.
  induction e;intros env i c d k;cbn[abstract1 closeN readAt constsResolve];try reflexivity.
  - destruct(n=?i);reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2,(GeneratedMinorResolution.close_same e2 env 0 1);reflexivity.
  - rewrite IHe1,IHe2,(GeneratedMinorResolution.close_same e2 env 0 1);reflexivity.
  - rewrite IHe1,IHe2,IHe3,(GeneratedMinorResolution.close_same e3 env 0 1);reflexivity.
  - rewrite IHe;reflexivity.
Qed.
Lemma telescope_fields:forall fs body env dep,
  constsResolve env(readAt 0(closeTelescope fs dep body))=true->
  forall d,ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields d fs).
Proof.
  induction fs as[|a fs ih];intros body env dep hl d e he;[contradiction|].
  change(constsResolve env(closeN 0 0 a)&&
    constsResolve env(closeN 0 1(abstract1(closeTelescope fs(S dep)body)dep 0))=true)in hl.
  rewrite abstract_same in hl;apply andb_true_iff in hl as[ha ht].
  destruct he as[<-|he];[unfold readAt;rewrite GeneratedMinorResolution.close_same;exact ha|exact(ih body env(S dep)ht(S d)e he)].
Qed.
Theorem generated_prefix:forall g c ty env,classGenRecTy g c=Some ty->constsResolve env ty=true->
  ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields 0(genPrefix g)).
Proof.
  intros g c ty env hg ht;unfold classGenRecTy in hg;destruct(genMajor g c(length(genPrefix g)))as[[ifs major]|];try discriminate.
  inversion hg;subst ty.
  pose proof(telescope_fields _ _ env 0(MinorDeclarationSupport.original_resolves _ env ht)0)as hf.
  rewrite GeneratedRecursorLevels.readFields_append in hf;intros e he;apply hf;apply in_or_app;left;exact he.
Qed.
Theorem checked_prefix:forall ops env g k rc incoming c cv,classRecTyOk ops env g k rc incoming c=ret cv->
  ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields 0(genPrefix g)).
Proof.
  intros ops env g k rc incoming c cv ht.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht)as[_[_[_[_[_[hg[hc _]]]]]]].
  apply(generated_prefix g c(cv_type cv)env hg);exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2 hc))))))).
Qed.
Section Fit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem resolved_fit:forall cval cval' env env',EnvironmentGrowth.Grows env cval env' cval'->
  forall phi fs,ResolvedBlockValues.FieldsResolve env fs->forall rho xs,
  HoleMonotonicity.SpineFit cval env phi rho fs xs->HoleMonotonicity.SpineFit cval' env' phi rho fs xs.
Proof.
  intros cval cval' env env' hg phi fs;induction fs as[|a fs ih];intros hr rho[|x xs]hf;try contradiction;[exact I|].
  destruct hf as[hx hf];split.
  - rewrite(GrowingReading.resolved env cval env' cval' hg a(hr a(or_introl eq_refl))phi rho);exact hx.
  - apply ih;[intros e he;exact(hr e(or_intror he))|exact hf].
Qed.
Lemma append_fit:forall cval env phi fs gs rho xs ys,
  HoleMonotonicity.SpineFit cval env phi rho fs xs->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList xs rho)gs ys->
  HoleMonotonicity.SpineFit cval env phi rho(fs++gs)(xs++ys).
Proof.
  intros cval env phi fs;induction fs;intros gs rho[|x xs]ys hx hy;try contradiction;[exact hy|].
  destruct hx as[hx hrest];split;[exact hx|apply IHfs;assumption].
Qed.
Theorem generated_fit:forall cval sourceenv prefix_cval prefixenv later_cval laterenv phi,
  EnvironmentGrowth.Grows sourceenv cval laterenv later_cval->
  EnvironmentGrowth.Grows prefixenv prefix_cval laterenv later_cval->
  forall ops g k rc incoming c cv,
  classRecTyOk ops prefixenv g k rc incoming c=ret cv->
  forall source base values fs x fvs res xs,
  HoleMonotonicity.SpineFit prefix_cval prefixenv phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res)->
  GeneratedMinorResolution.Resolves sourceenv(ctorDeclared x)->
  NormalTelescopeDomains.TypedReads cval sourceenv phi source(HoleMonotonicity.consList values base)fs
    (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD fvs))->
  HoleMonotonicity.SpineFit cval sourceenv phi source fs xs->
  HoleMonotonicity.SpineFit later_cval laterenv phi base
    (FlatTelescopeAccessibility.readFields 0(genPrefix g++map fvarTypeD fvs))(values++xs).
Proof.
  intros cval sourceenv prefix_cval prefixenv later_cval laterenv phi hg hp ops g k rc incoming c cv ht
    source base values fs x fvs res xs hv ho hr hd hx.
  rewrite GeneratedRecursorLevels.readFields_append;apply append_fit.
  - apply(resolved_fit _ _ _ _ hp phi _ (checked_prefix _ _ _ _ _ _ _ _ ht));exact hv.
  - apply(resolved_fit _ _ _ _ hg phi _ (GrowingMinorTypeReading.readFields_resolve _ sourceenv _
      (proj1(GeneratedMinorResolution.open_domains _ _ _ _ _ ho sourceenv hr)))).
    exact(proj1(NormalTelescopeDomains.fit_transfer cval sourceenv phi _ _ _ _ hd xs)hx).
Qed.
End Fit.
End GeneratedRuleDomains.
Print Assumptions GeneratedRuleDomains.generated_fit.
