(** The exact normal-form table entry selected by classCtorOf supplies
    the source generator's walked domains. Their readings equal the LFP
    datum fields in the installed-former frame, at any actual prefix
    depth. All telescope paths below come from executed checks/generation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc U4Slots FieldWalkFacts FieldInvariants FlatBlockAccess CtorDataExtraction
  FlatRecordedData ClassCtorFacts FreeReplacementReading RestoredCtorReading RestoredTelescopeSyntax RestoredTelescopeReading GeneratedLambdaReading.
Import ListNotations.
Unset Implicit Arguments.
Module RecordedFieldReading.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading.
Lemma apps_scope:forall xs head dep,Scoped dep head->Forall(Scoped dep)xs->Scoped dep(mkAppN head xs).
Proof.
  induction xs as[|x xs ih];intros head dep hh hxs;[exact hh|].
  inversion hxs as[|? ? hx htail];subst;cbn[mkAppN];apply ih;[destruct hh,hx;split;cbn[fvarRange bvarBound];lia|exact htail].
Qed.
Theorem restoration_safe:forall ctx dt,ctxNumParams ctx<=dt->
  (forall e,In e(ctxParams ctx)->Scoped(ctxNumParams ctx)e)->SafeImages(hiAt ctx 0)dt(nestHoleImg ctx[]).
Proof.
  intros ctx dt hdepth hparams;split.
  - intros i e hi he;cbn[nestHoleImg]in he;destruct((ctxNumParams ctx<=?i)&&(i <? hiAt ctx 0));[|discriminate].
    inversion he;subst;apply apps_scope;[split;cbn[fvarRange bvarBound];lia|].
    apply Forall_forall;intros e he';destruct(hparams e he')as[hf hb];split;[lia|exact hb].
  - intros i hi he;cbn[nestHoleImg]in he;assert(hb:(i <? hiAt ctx 0)=true)by(apply Nat.ltb_lt;exact hi).
    rewrite hb,andb_true_r in he;destruct(ctxNumParams ctx<=?i)eqn:hlo;[discriminate|apply Nat.leb_gt in hlo;lia].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (u:nat->nat)(ids:nat->list Expr)(params:nat->V)(candidate:nat->V)(depth:nat)(target:nat->V).
Local Abbreviation source:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params candidate).
Hypothesis params_scoped:forall e,In e(ctxParams ctx)->Scoped(ctxNumParams ctx)e.
Hypothesis depth_params:ctxNumParams ctx<=depth.
Hypothesis parameter_slots:forall i,i<ctxNumParams ctx->target(depth-1-i)=params(ctxNumParams ctx-1-i).
Hypothesis former_values:forall m c,nth_error(ctxNames ctx)m=Some c->
  SpineModel.apps(interp cval env phi target(EConst c(map LParam(ctxLps ctx))))
    (map(fun e=>interp cval env phi target(readAt depth e))(ctxParams ctx))=
  MemberHoleFrames.holeVal C M H cval env phi u ids params candidate m.
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Lemma initial_closed:ClosedImages(nestHoleImg ctx[]).
Proof. intros i e hi;eapply RestoredCtorReading.hole_images_closed;[intros a ha;exact(proj2(params_scoped a ha))|exact hi]. Qed.
Lemma initial_safe:SafeImages(hiAt ctx 0)depth(nestHoleImg ctx[]).
Proof. apply restoration_safe;assumption. Qed.
Lemma initial_law:FreeVariableReplacementReading.FreeImageLaw cval env phi(nestHoleImg ctx[])(hiAt ctx 0)depth source target.
Proof. apply RestoredCtorReading.image_law;assumption. Qed.
Theorem recorded_domains:forall holes ca out d declared fvs tail ws,
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  openPisAtFvars(snd ca)declared depth=Some(fvs,tail)->
  targetPiDomsWith fvs(nfType(FlatRecordedData.record ctx ca d))=Some ws->
  DomainsRead cval env phi(hiAt ctx 0)depth source target(FlatBlockAccessibility.datumNormals d)ws.
Proof.
  intros holes ca out d declared fvs tail ws[[hd hguards][hn hrest]]hs ho hw.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hd hs)as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hd)as[_[_ hlen]].
  pose proof(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ ho))as hfv.
  apply(source_domains_read cval env phi(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)depth
    (FlatBlockAccessibility.datumResult d)(nestHoleImg ctx[])fvs ws source target).
  - exact hfields.
  - rewrite hlen;exact hleaf.
  - exact initial_closed.
  - exact initial_safe.
  - exact initial_law.
  - lia.
  - exact(openPisAtFvars_openers _ _ _ _ _ ho).
  - exact hw.
Qed.
Theorem generated_fields_read:forall p tys rd ms c ca x table holes out d g recOf rlvls rhs,
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->
  In(FlatRecordedData.record ctx ca d)table->length(genPrefix g)=depth->classGenRule g recOf rlvls c x=Some rhs->
  exists fvs tail ws,openPisAtFvars(ctorNumFields x)(ctorDeclared x)depth=Some(fvs,tail) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\
    DomainsRead cval env phi(hiAt ctx 0)depth source target(FlatBlockAccessibility.datumNormals d)ws.
Proof.
  intros p tys rd ms c ca x table holes out d g recOf rlvls rhs hd hs hc hsub hu hin hdepth hg.
  destruct(ClassCtorFacts.classCtorOf_walked _ _ _ _ _ _ _ _ _ table(FlatRecordedData.record ctx ca d)hc hsub hu hin eq_refl)as[hv[hn hw]].
  destruct(GeneratedLambdaReading.generated_parts _ _ _ _ _ _ hg)as[tail[fvs[ws[ihs[ho[hws hgen]]]]]].
  rewrite hdepth in ho;exists fvs,tail,ws;split;[exact ho|split;[exact hws|]].
  rewrite hn in ho;rewrite hw in hws;eapply recorded_domains;eassumption.
Qed.
Theorem generated_fields_fit:forall p tys rd ms c ca x table holes out d g recOf rlvls rhs,
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->
  In(FlatRecordedData.record ctx ca d)table->length(genPrefix g)=depth->classGenRule g recOf rlvls c x=Some rhs->
  exists fvs tail ws,openPisAtFvars(ctorNumFields x)(ctorDeclared x)depth=Some(fvs,tail) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\ forall ys,
    HoleMonotonicity.SpineFit cval env phi source(FlatBlockAccessibility.normalFields ctx d)ys<->
    HoleMonotonicity.SpineFit cval env phi target(FlatTelescopeAccessibility.readFields depth ws)ys.
Proof.
  intros p tys rd ms c ca x table holes out d g recOf rlvls rhs hd hs hc hsub hu hin hdepth hg.
  destruct(generated_fields_read p tys rd ms c ca x table holes out d g recOf rlvls rhs hd hs hc hsub hu hin hdepth hg)
    as[fvs[tail[ws[ho[hw hr]]]]];exists fvs,tail,ws;split;[exact ho|split;[exact hw|intro ys;apply domains_fit;exact hr]].
Qed.
End Reading.
End RecordedFieldReading.
Print Assumptions RecordedFieldReading.generated_fields_fit.
