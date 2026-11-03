(** Assemble each actual source-generated minor type as the graph step's
    minor type. IH rows, their scopes, prior-motive lookup, and the typed
    result-index projection are derived here. Atomic named assignments,
    field-domain agreement and original/retained index reading are the
    previously proved installation bridges, kept explicit in this API. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc U4Slots FieldWalkFacts FieldInvariants CtorReturn FlatBlockAccess IndexedCtor
  FlatFieldTelescope ConstructorReturnTyping RecursiveMinor FlatRecursor TupleTower
  FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths
  GeneratedSlotList GeneratedMinorReading GeneratedMinorSlotReading GeneratedMinorScopes ClassMotiveOrder
  GeneratedRecursorTypeReading GeneratedMinorTypeReading GeneratedMinorConclusion GeneratedMajorReading
  NormalTelescopeDomains OpenTelescopeReading ClassFieldBounds.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths.
Section Models.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Lemma result_fits:forall m j d ty,m<k->nth_error(data m)j=Some d->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m)->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)(GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs).
Proof.
  intros m j d ty hm hd hh har xs hx;assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
  destruct(checked m hm d hin)as[hdr hguards].
  assert(ht:TypeAt cval env phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { apply(proj1(graded m hm d hin(frame carrier)(frame carrier)
      ltac:(apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params);apply(Tuples.lfpTuple_mem C M H)))). }
  pose proof(ConstructorReturnTyping.fieldsD_tail_type C M H cval env phi ops ctx[]whnf_reading
    _ _ _ _ _ _ _ hdr(scoped m hm d hin)(frame carrier)ht xs hx)as htail.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hlen;
    unfold FlatBlockAccessibility.normalFields in hlen;rewrite ConstructorFieldInvariants.readFields_length in hlen.
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hn]].
  unfold GeneratedMinorConclusion.resultArgs.
  assert(hres:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx d))
    by(unfold FlatBlockAccessibility.results;rewrite nth_error_map,hd;reflexivity).
  rewrite(nth_error_nth _ _ []hres).
  change(HoleMonotonicity.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))
      (map(readAt(hiAt ctx 0+FlatBlockAccessibility.datumN d))(getAppArgs(FlatBlockAccessibility.datumResult d))))).
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia);rewrite hdep in htail|-*.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(FlatBlockAccessibility.datumN d)u ids params carrier m
    (FlatBlockAccessibility.datumResult d)ty xs(Tuples.lfpTuple_mem C M H _ _ _ _)hm ltac:(lia)hh har htail).
Qed.
Variables(m j:nat)(d:FlatBlockAccessibility.CtorDatum)(g:ClassGen)(c:nat)(x:ClassCtor)(pos:nat)(rd:ClassRead)(ihmeta:list(nat*nat))
  (p:InductiveBlocks.BlockShape)(tys:list Expr)(ms:list TargetMajor)(ca:ConstantVal*nat).
(* [BlockShape] is the parsed inductive block consumed by classCtorOf. *)
Local Abbreviation dep:=(genNumParams g+pos).
Variables(f:nat->option Expr)(values:list V)(base:nat->V)(motives:nat->V)(slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation target:=(HoleMonotonicity.consList values base).
Hypothesis member:m<k.
Hypothesis datum:nth_error(data m)j=Some d.
Hypothesis slot_order:ClassMotiveOrder.Ordered 0(readSlots rd).
Hypothesis class_ctor:classCtorOf ops env p tys rd ms c ca=ret x.
Hypothesis minor_slot:classMinorSlot rd c(cv_name(ctorVal x))=ret(pos,ihmeta).
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis matches:Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)(slots m j).
Hypothesis field_count:ctorNumFields x=length(FlatBlockAccessibility.datumNormals d).
Hypothesis walked:ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)).
Hypothesis declared_scope:Scoped dep(ctorDeclared x).
Hypothesis arguments_scope:forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a.
Hypothesis images_closed:ClosedImages f.
Hypothesis images_safe:SafeImages(hiAt ctx 0)dep f.
Hypothesis images_law:FreeVariableReplacementReading.FreeImageLaw cval env phi f(hiAt ctx 0)dep(frame carrier)target.
Hypothesis values_length:length values=dep.
Hypothesis root_images:forall row s,GeneratedSlotList.Matches ctx ids d row s->In row(GeneratedSlotList.rows x)->
  exists name levels ps,f(ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name levels)ps) /\
    majorNumParams(nth(fst(snd row))(genClasses g)defaultMajor)=length ps.
Hypothesis own_motive:forall position,motiveSlot rd c=Some position->motives m=nth(genNumParams g+position)values(P.pt C M).
Hypothesis slot_motives:forall row s,GeneratedSlotList.Matches ctx ids d row s->In row(GeneratedSlotList.rows x)->
  forall position,motiveSlot rd(fst(snd row))=Some position->
  motives(RecursiveMinor.slotTarget s)=nth(genNumParams g+position)values(P.pt C M).
Hypothesis index_props:forall t,t<k->u t=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids t)).
Hypothesis result_head:exists ty,getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty.
Hypothesis result_arity:length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m).
Hypothesis field_domains:forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  NormalTelescopeDomains.TypedReads cval env phi(frame carrier)target(FlatBlockAccessibility.normalFields ctx d)
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)).
Hypothesis result_read:forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  GeneratedMinorConclusion.indices C M H cval env phi g c dep(ctorNumFields x)res(HoleMonotonicity.consList xs target)=
  GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs.
Hypothesis constructor_read:forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  SpineModel.apps(interp cval env phi target(EConst(cv_name(ctorVal x))(majorLevels(nth c(genClasses g)defaultMajor))))
    (GeneratedMajorReading.parameterValues C M H cval env phi g c dep target++xs)=IndexedConstructors.injection C M w j xs.
Theorem type_read:forall ty,minorTy g c x dep=Some ty->
  interp cval env phi target(readAt dep ty)=
    RecursiveMinor.minorType C M H cval env phi ctx w u ids params data slots(FlatRecursor.bound C M H ids motives)m j d.
Proof.
  intros ty hty;destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ hty)as[fvs[res[ws[ihs[ho[hw[hi he]]]]]]].
  assert(hin:In d(data m))by(eapply nth_error_In;exact datum).
  destruct(checked m member d hin)as[hdr hguards].
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hdr(scoped m member d hin))as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hn]];rewrite <-hn in hleaf.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hfvs.
  pose proof(openPisAtFvars_openers _ _ _ _ _ ho)as hopen.
  assert(hrowmot:forall row,In row(GeneratedSlotList.rows x)->Scoped dep(motVar g(fst(snd row)))).
  { intros[i[t tele]]hr;destruct(GeneratedSlotList.rows_member _ _ _ _ hr)as[hidx hk].
    destruct(ClassMotiveOrder.fields_before _ _ _ _ _ _ _ _ _ _ _ slot_order class_ctor minor_slot i t tele hk)as[position[hp hb]].
    unfold motVar,slotVar;cbn[fst snd];rewrite gen_slots.
    change(motiveSlot(mkClassRead(readSlots rd)[])t=Some position)in hp.
    rewrite hp;split;cbn[fvarRange bvarBound];[change(S(genNumParams g+position)<=genNumParams g+pos);lia|reflexivity]. }
  assert(hihs:ConstructorU4Slots.FieldsScoped(dep+ctorNumFields x)ihs).
  { exact(GeneratedMinorScopes.ihs_scoped g x dep fvs ws ctx ids d f(slots m j)ihs matches hfields hleaf
      images_closed images_safe ltac:(lia)hfvs hopen walked hw hrowmot hi). }
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ ho declared_scope)as[_[hdoms hres]].
  assert(hall:ConstructorU4Slots.FieldsScoped dep(map fvarTypeD fvs++ihs)).
  { apply GeneratedRecursorTypeReading.scoped_append;[exact hdoms|rewrite length_map,hfvs;exact hihs]. }
  destruct(ClassMotiveOrder.minor_before _ _ _ _ _ slot_order minor_slot)as[[position[hp hb]]hother].
  assert(hpg:motiveSlot(mkClassRead(genSlots g)[])c=Some position)by(rewrite gen_slots;exact hp).
  assert(hpb:genNumParams g+position<dep)by(change(genNumParams g+position<genNumParams g+pos);lia).
  pose proof(GeneratedMinorConclusion.scoped g c x dep fvs res position ho declared_scope hpg hpb arguments_scope)as[hcon hconb].
  unfold RecursiveMinor.minorType.
  apply(GeneratedMinorTypeReading.generated_type C M H cval env phi g c x dep ty fvs res ws ihs hty ho hw hi hall).
  - rewrite length_app,length_map,hfvs;lia.
  - exact(field_domains fvs res ho).
  - symmetry;exact(Forall2_length matches).
  - intros xs hx l s hs prior hprior.
    destruct(GeneratedMinorScopes.forall2_nth _ _ _ _ _ matches l s hs)as[row[hr hm]].
    destruct(root_images row s hm(nth_error_In _ _ hr))as[name[levels[ps[hroot hnp]]]].
    destruct row as[i[t tele]];destruct(GeneratedSlotList.rows_member _ _ _ _ (nth_error_In _ _ hr))as[hidx hk].
    destruct(ClassMotiveOrder.fields_before _ _ _ _ _ _ _ _ _ _ _ slot_order class_ctor minor_slot i t tele hk)as[rpos[hrp hrb]].
    eapply(GeneratedMinorSlotReading.runtime_row C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded former_arity
      m j d xs member datum hx g x dep fvs res ws l(i,(t,tele))s f values base prior name levels ps motives rpos
      hr hm ho field_count walked hw images_closed images_safe images_law values_length hprior hroot hnp).
    + rewrite gen_slots;exact hrp.
    + change(genNumParams g+rpos<genNumParams g+pos);lia.
    + exact(slot_motives _ _ hm(nth_error_In _ _ hr)rpos hrp).
    + apply index_props;exact(proj1(proj2(proj2 hm))).
  - intros xs hx prior hprior.
    pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hxs;
      unfold FlatBlockAccessibility.normalFields in hxs;rewrite ConstructorFieldInvariants.readFields_length in hxs.
    rewrite <-hprior.
    apply(GeneratedMinorConclusion.bound_read C M H cval env phi ctx w u ids params data g c x dep fvs res position ho declared_scope hpg hpb arguments_scope
      m j values xs prior base motives values_length ltac:(lia)(own_motive position hp)(result_read fvs res ho xs hx)).
    + destruct result_head as[t ht];exact(result_fits m j d t member datum ht result_arity xs hx).
    + exact(index_props m member).
    + exact(constructor_read xs hx).
Qed.
Theorem selected_member:forall pre allvalues,
  prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  NoDup(map(fun x'=>cv_name(ctorVal x'))(nth c(genCtors g)[]))->In x(nth c(genCtors g)[])->
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)allvalues->
  values=firstn dep allvalues->
  nth dep allvalues(P.pt C M) ∈ˢ
    RecursiveMinor.minorType C M H cval env phi ctx w u ids params data slots(FlatRecursor.bound C M H ids motives)m j d.
Proof.
  intros pre allvalues hpre hparams hu hx hfit hv.
  destruct(GeneratedMinorReading.minor_member C M H cval env phi g pre rd pos c x ihmeta
    gen_slots hpre hparams minor_slot hu hx base allvalues hfit)as[ty[ht hm]].
  rewrite <-hv in hm;pose proof(type_read ty ht)as hread;unfold ST in hm,hread;rewrite hread in hm;exact hm.
Qed.
End Models.
End GeneratedMinorModel.
Print Assumptions GeneratedMinorModel.type_read.
Print Assumptions GeneratedMinorModel.selected_member.
