(** Exact source IH type rows are the corresponding retained recursive
    slots, even after earlier IH arguments extend the runtime frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc U4Slots FlatBlockAccess IndexedCtor RecursiveMinor
  FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths
  RecursiveImageFrames RecursivePathCount GeneratedSlotList GeneratedMinorReading GeneratedSlotReading RecursiveSlotModel FlatRecursor TupleTower
  GeneratedPrefixReading BlockParameterValues CtorReturn FieldInvariants FieldWalkFacts FlatFieldTelescope.
From ConLeche Require Import GeneratedMinorSlotReading SourceClaims SourceFrame SourceFramedReading SourceFieldInvariants SourceGeneratedSlotReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMinorSlotReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths.
Import GeneratedMinorSlotReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Proof. intros d e nf hf hr;exact(proj1(normal d e nf hr hf)). Qed.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem row_type:forall m j d xs,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall g x dep fvs ws l row s f target name levels ps motives,
  nth_error(GeneratedSlotList.rows x)l=Some row->GeneratedSlotList.Matches ctx ids d row s->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->ClosedImages f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  let image:=imagesAfter f(hiAt ctx 0)(firstn(RecursiveMinor.slotIndex s)fvs)in
  let endpoint:=dep+ctorNumFields x+l in
  SafeImages(hiAt ctx 0+RecursiveMinor.slotIndex s)endpoint image->
  FreeVariableReplacementReading.FreeImageLaw cval env phi image(hiAt ctx 0+RecursiveMinor.slotIndex s)endpoint
    (RecursiveSlotModel.source C M H cval env phi ctx w u ids params data xs s)target->
  image(ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name levels)ps)->
  majorNumParams(nth(fst(snd row))(genClasses g)defaultMajor)=length ps->
  Scoped endpoint(motVar g(fst(snd row)))->Scoped endpoint(nth(RecursiveMinor.slotIndex s)fvs defaultExpr)->
  interp cval env phi target(readAt endpoint(motVar g(fst(snd row))))=motives(RecursiveMinor.slotTarget s)->
  interp cval env phi target(readAt endpoint(nth(RecursiveMinor.slotIndex s)fvs defaultExpr))=RecursiveSlotModel.field C M xs s->
  (u(RecursiveMinor.slotTarget s)=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids(RecursiveMinor.slotTarget s))))->
  exists ty,GeneratedMinorReading.ihType g x dep fvs ws l=Some ty /\
    interp cval env phi target(readAt endpoint ty)=RecursiveMinor.slotType C M H cval env phi ctx w u ids params data
      (FlatRecursor.bound C M H ids motives)xs s.
Proof.
  intros m j d xs hm hd hx g x dep fvs ws l row s f target name levels ps motives hr hs hfields hleaf hc hlen hopen hwalk hws;
    cbn zeta;intros hsafe hlaw hroot hnp hmot hfield hmotread hfieldread hprop.
  pose proof(actual_type g x dep fvs ws ctx ids d l row s f hr hs hfields hleaf hc hlen hopen hwalk hws)as hty.
  eexists;split;[exact hty|];cbn zeta;rewrite hnp.
  apply(SourceGeneratedSlotReading.type_read C M H env model phi ops ctx w u ids params data normal checked annotated former_arity
    m j d xs s hm hd hx(proj1(proj2 hs))_ _ target name levels ps _ _ motives).
  - apply imagesAfter_closed;[exact hc|apply forall_firstn;exact(openers_closed dep fvs hopen)].
  - exact hsafe.
  - exact hlaw.
  - exact hroot.
  - exact hmot.
  - exact hfield.
  - exact hmotread.
  - exact hfieldread.
  - exact hprop.
Qed.
Lemma opener_value:forall n e dep fvs tail,openPisAtFvars n e dep=Some(fvs,tail)->
  forall i xs prior rho,i<n->length xs=n->
  interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs rho))
    (readAt(dep+n+length prior)(nth i fvs defaultExpr))=nth i xs(P.pt C M).
Proof.
  intros n e dep fvs tail ho i xs prior rho hi hx.
  destruct(openPisAtFvars_vars _ _ _ _ _ ho)as[hlen hvars].
  destruct(hvars i(nth i fvs defaultExpr)ltac:(apply nth_error_nth';lia))as[ty ->].
  cbn[readAt closeN interp];rewrite ConstructorReturnReading.consList_high by lia.
  replace(0+(dep+n+length prior-1-(dep+i))-length prior)with(length xs-1-i)by lia.
  apply BlockParameterValues.consList_nth;lia.
Qed.
Theorem runtime_row:forall m j d xs,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall g x dep fvs res ws l row s f values base prior name levels ps motives position,
  nth_error(GeneratedSlotList.rows x)l=Some row->GeneratedSlotList.Matches ctx ids d row s->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  ctorNumFields x=length(FlatBlockAccessibility.datumNormals d)->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  ClosedImages f->SafeImages(hiAt ctx 0)dep f->
  FreeVariableReplacementReading.FreeImageLaw cval env phi f(hiAt ctx 0)dep(frame carrier)(HoleMonotonicity.consList values base)->
  length values=dep->length prior=l->
  f(ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name levels)ps)->
  majorNumParams(nth(fst(snd row))(genClasses g)defaultMajor)=length ps->
  motiveSlot(mkClassRead(genSlots g)[])(fst(snd row))=Some position->genNumParams g+position<dep->
  motives(RecursiveMinor.slotTarget s)=nth(genNumParams g+position)values(P.pt C M)->
  (u(RecursiveMinor.slotTarget s)=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids(RecursiveMinor.slotTarget s))))->
  exists ty,GeneratedMinorReading.ihType g x dep fvs ws l=Some ty /\
    interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base)))
      (readAt(dep+ctorNumFields x+l)ty)=RecursiveMinor.slotType C M H cval env phi ctx w u ids params data
        (FlatRecursor.bound C M H ids motives)xs s.
Proof.
  intros m j d xs hm hd hx g x dep fvs res ws l row s f values base prior name levels ps motives position
    hr hs hopen hcount hwalk hws hc hsafe hlaw hvalues hprior hroot hnp hpos hpbound hmot hprop.
  assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
  destruct(checked m hm d hin)as[hder hguards].
  destruct(SourceFieldInvariants.fields_scoped ops env normal_frame ctx[] _ _ _ _ _ _ _ hder(proj1(annotated m hm d hin)))as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hder)as[_[_ hn]].
  rewrite <-hn in hleaf.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ hopen))as hvlen.
  pose proof(openPisAtFvars_openers _ _ _ _ _ hopen)as hopeners.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hxlen.
  unfold FlatBlockAccessibility.normalFields in hxlen;rewrite ConstructorFieldInvariants.readFields_length in hxlen.
  assert(hidx:RecursiveMinor.slotIndex s<length fvs).
  { destruct hs as[hi[[hk[ht[hnf hp]]][hbound hlen]]];rewrite hvlen,hcount;apply nth_error_Some;rewrite hnf;discriminate. }
  destruct(runtime_images cval env phi fvs(hiAt ctx 0)dep f(frame carrier)(HoleMonotonicity.consList values base)
    hopeners hc hsafe hlaw xs(RecursiveMinor.slotIndex s)prior ltac:(lia)ltac:(lia))as[hclosed[hsafe' hlaw']].
  replace(length xs)with(ctorNumFields x)in hsafe',hlaw' by lia;rewrite hprior in hsafe',hlaw'.
  apply(row_type m j d xs hm hd hx g x dep fvs ws l row s f
    (HoleMonotonicity.consList prior(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base)))name levels ps motives
    hr hs hfields hleaf hc ltac:(lia)hopeners hwalk hws hsafe' hlaw').
  - rewrite RecursivePathCount.imagesAfter_below;[exact hroot|destruct hs as[_[_[ht _]]];unfold hiAt;lia].
  - exact hnp.
  - unfold motVar,slotVar;rewrite hpos;split;cbn[fvarRange bvarBound];lia.
  - destruct(proj2(openPisAtFvars_vars _ _ _ _ _ hopen)(RecursiveMinor.slotIndex s)(nth(RecursiveMinor.slotIndex s)fvs defaultExpr)
      ltac:(apply nth_error_nth';exact hidx))as[ty ->];split;cbn[fvarRange bvarBound];lia.
  - rewrite hmot.
    pose proof(GeneratedPrefixReading.motive_value C M H cval env phi g(fst(snd row))position hpos values(xs++prior)base ltac:(lia))as hh.
    rewrite length_app,hvalues,hprior in hh;replace(length xs)with(ctorNumFields x)in hh by lia.
    rewrite <-(FlatFieldTelescope.consList_append V xs prior(HoleMonotonicity.consList values base))in hh.
    replace(dep+ctorNumFields x+l)with(dep+(ctorNumFields x+l))by lia;exact hh.
  - unfold RecursiveSlotModel.field;rewrite <-hprior.
    apply(opener_value _ _ _ _ _ hopen);lia.
  - exact hprop.
Qed.
End Reading.
End SourceMinorSlotReading.
Print Assumptions SourceMinorSlotReading.row_type.
Print Assumptions SourceMinorSlotReading.runtime_row.
