(** The source minor conclusion applies its selected motive to the actual
    result-index vector and named constructor application. Earlier IH
    arguments disappear by scope, and tuple projection is justified by
    typed indices rather than injectivity of proof-irrelevant tuples. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc HoleFrame CtorReturn FieldInvariants FlatFieldTelescope
  GeneratedMinorReading GeneratedPrefixReading GeneratedIHReading GeneratedRecursorTypeReading GeneratedMajorReading
  OpenTelescopeReading RecursiveIndexReading RecordedFieldReading GeneratedIHTypeReading RecursiveMinor FlatRecursor FlatBlockAccess IndexedCtor TupleTower TupleProjection.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorConclusion.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Theorem scoped:forall g c x dep fvs res position,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->Scoped dep(ctorDeclared x)->
  motiveSlot(mkClassRead(genSlots g)[])c=Some position->genNumParams g+position<dep->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->
  Scoped(dep+ctorNumFields x)(GeneratedMinorReading.conclusion g c x fvs res).
Proof.
  intros g c x dep fvs res position ho hd hs hp ha.
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ ho hd)as[hlen[hfields hres]].
  unfold GeneratedMinorReading.conclusion;apply RecordedFieldReading.apps_scope.
  - unfold motVar,slotVar;rewrite hs;split;cbn[fvarRange bvarBound];lia.
  - apply Forall_forall;intros a hi;apply in_app_iff in hi as[hi|hi].
    + apply(RecursiveIndexReading.args_scoped _ _ hres a);eapply GeneratedIHTypeReading.skip_member;exact hi.
    + destruct hi as[<-|[]];apply RecordedFieldReading.apps_scope;[split;cbn[fvarRange bvarBound];lia|].
      apply Forall_forall;intros a hi;apply in_app_iff in hi as[hi|hi].
      * destruct(ha a hi);split;lia.
      * eapply Forall_forall;[exact(GeneratedRecursorTypeReading.openers_scope _ _ _ _ _ ho)|exact hi].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition indices g c dep n res rho:=map(fun a=>interp cval env phi rho(readAt(dep+n)a))
  (skipn(majorNumParams(nth c(genClasses g)defaultMajor))(getAppArgs res)).
Theorem read:forall g c x dep fvs res position,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->Scoped dep(ctorDeclared x)->
  motiveSlot(mkClassRead(genSlots g)[])c=Some position->genNumParams g+position<dep->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->
  forall values xs prior base,length values=dep->length xs=ctorNumFields x->
  interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base)))
    (readAt(dep+ctorNumFields x+length prior)(GeneratedMinorReading.conclusion g c x fvs res))=
  SpineModel.apps(nth(genNumParams g+position)values(P.pt C M))
    (indices g c dep(ctorNumFields x)res(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))++
      [SpineModel.apps(interp cval env phi(HoleMonotonicity.consList values base)
        (EConst(cv_name(ctorVal x))(majorLevels(nth c(genClasses g)defaultMajor))))
        (GeneratedMajorReading.parameterValues C M H cval env phi g c dep(HoleMonotonicity.consList values base)++xs)]).
Proof.
  intros g c x dep fvs res position ho hd hs hp ha values xs prior base hv hx.
  rewrite(GeneratedIHReading.old_read C M H cval env phi _ _ (scoped g c x dep fvs res position ho hd hs hp ha)prior _).
  unfold GeneratedMinorReading.conclusion,readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_app;cbn[map].
  pose proof(GeneratedPrefixReading.motive_value C M H cval env phi g c position hs values xs base ltac:(lia))as hm;
    rewrite hv,hx in hm;unfold ST,readAt in hm;unfold ST;rewrite hm.
  rewrite map_app;cbn[map].
  rewrite closeN_mkAppN,SpineModel.interp_apps;cbn[closeN];rewrite !map_app,!map_map.
  pose proof(GeneratedIHReading.openers_read C M H cval env phi _ _ _ _ _ ho xs(HoleMonotonicity.consList values base)hx)as hfv;
    unfold ST,readAt in hfv;rewrite hfv.
  assert(hargs:map(fun a=>interp cval env phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))(closeN(dep+ctorNumFields x)0 a))
      (majorArgs(nth c(genClasses g)defaultMajor))=
    GeneratedMajorReading.parameterValues C M H cval env phi g c dep(HoleMonotonicity.consList values base)).
  { apply map_ext_in;intros a hin;rewrite <-hx;exact(GeneratedIHReading.old_read C M H cval env phi a dep(ha a hin)xs _). }
  unfold ST in hargs;rewrite hargs;reflexivity.
Qed.
Variables(ctx:NestCtx)(w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation idx:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u idx frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Definition resultArgs m j xs:=map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))
  (nth j(FlatBlockAccessibility.results ctx data m)[]).
Theorem bound_read:forall g c x dep fvs res position,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->Scoped dep(ctorDeclared x)->
  motiveSlot(mkClassRead(genSlots g)[])c=Some position->genNumParams g+position<dep->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->
  forall m j values xs prior base motives,length values=dep->length xs=ctorNumFields x->
  motives m=nth(genNumParams g+position)values(P.pt C M)->
  indices g c dep(ctorNumFields x)res(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))=resultArgs m j xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)(resultArgs m j xs)->
  (u m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids m)))->
  SpineModel.apps(interp cval env phi(HoleMonotonicity.consList values base)
    (EConst(cv_name(ctorVal x))(majorLevels(nth c(genClasses g)defaultMajor))))
    (GeneratedMajorReading.parameterValues C M H cval env phi g c dep(HoleMonotonicity.consList values base)++xs)=
      IndexedConstructors.injection C M w j xs->
  interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base)))
    (readAt(dep+ctorNumFields x+length prior)(GeneratedMinorReading.conclusion g c x fvs res))=
  FlatRecursor.bound C M H ids motives(RecursiveMinor.node C M H cval env phi ctx w u ids params data m j xs).
Proof.
  intros g c x dep fvs res position ho hd hs hp ha m j values xs prior base motives hv hx hm hi hf hprop hc.
  rewrite(read g c x dep fvs res position ho hd hs hp ha values xs prior base hv hx),hi,<-hm,hc.
  unfold RecursiveMinor.node;rewrite FlatRecursor.bound_tagged;unfold FlatRecursor.motive,IndexedConstructors.indexValue;fold(resultArgs m j xs).
  change(SpineModel.apps(motives m)(resultArgs m j xs++[IndexedConstructors.injection C M w j xs])=
    SpineModel.apps(motives m)(TupleTowers.projList C M(length(ids m))(TupleTowers.tupW C M(u m)(resultArgs m j xs))++[IndexedConstructors.injection C M w j xs])).
  rewrite(TupleProjection.projList_tupW C M H(u m)(length(ids m))
    (TupleTowers.teleOfFields C M H cval env phi params(ids m))(resultArgs m j xs)hprop).
  - reflexivity.
  - apply TupleTowers.fitsS_fields;exact hf.
Qed.
End Reading.
End GeneratedMinorConclusion.
Print Assumptions GeneratedMinorConclusion.bound_read.
