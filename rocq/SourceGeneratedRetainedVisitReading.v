(** Actual generated calls use positivity visits from the former-stage
    environment and semantic readings in the later constructor-stage model.
    Model extension transfers only the already typed retained fields;
    checker services stay in the environment where they executed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot CachedBlockStatic
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc CtorReturn FieldInvariants U4Slots NestedPosDeriv NestedPosShape NestedRecordScopes
  SourcePosTree SourceFrame SourceClaims SourceFramedReading SourceNestedReading SourceNestedFieldPrefix SourceFieldRootVisits
  StoredLfpDatum SourceNodeAdmissible RestoredTelescopeSyntax RestoredRecursivePath NestedFieldLeaf SourceFieldCallCore
  SourceClassCallSyntax SourceCallEntrySemantics ClassCanonicalEntry NestedCallOpening CallLeafReadback CallParameterOpening
  CheckedCallTie SourceCallImages SourceAdmittedCallImages SourceModelExtension SourceVisitedFieldExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedRetainedVisitReading.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall
  OpenSyntaxFacts OpenTyping FlatPositivityMono NestedPositivity.
Section Visit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(fuel:nat)(env:Env)(raw:InductiveBlocks.BlockShape)(rec:bool)(q:BlockPass).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation p:=(passShape q).
Variable oldmodel:EnvModel(passEnv q).
Variable envC:Env.
Variable model:EnvModel envC.
Hypothesis growth:SourceModelExtension.Holds(passEnv q)(em_cval oldmodel)envC(em_cval model).
Local Abbreviation cv:=(em_cval model).
Hypothesis static:CachedBlockStatic.Holds env.
Hypothesis passed:checkBlockPass ops env raw rec=ret q.
Variables(tys:list Expr)(ms:list TargetMajor).
Hypothesis classes:classesNfs ops envC p tys(passTable q)(passClasses q)=ret ms.
Variables(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(ns:list PosTree)
  (phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis normal:forall d e nf,opWhnf ops(passEnv q)d e=ret nf->SourceClaims.Red(passEnv q)oldmodel phi d e nf.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem checked:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cv envC ctx own blocks ns phi base xs root owner G prog sigma->
  forall rd c decl nf x us ds crest kinds nds cur visits,
  classCtorOf ops envC p tys rd ms c(decl,nf)=ret x->
  PosD ops(passEnv q)ctx(tele prog(hiAt ctx(length prog))nf 0 crest kinds nds cur)visits->
  In(nestCtorNf ctx prog(hiAt ctx(length prog))us ds decl nds cur)(majorNfs(nth c ms defaultMajor))->
  InductiveBlocks.memberNames p=ctxNames ctx->
  SourceFramedReading.At(passEnv q)oldmodel phi sigma(hiAt ctx(length prog))crest->
  forall fs,HoleMonotonicity.SpineFit cv envC phi sigma
    (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))nds)fs->
  forall i target teleCount,nth_error(ctorKinds x)i=Some(FieldRecursive target teleCount)->i<nf->
  forall rp fvs tail canonicalFields g vs indices,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)rp=Some(fvs,tail)->
  targetPiDomsWith fvs(ctorWalked x)=Some canonicalFields->
  nth target(genClasses g)defaultMajor=nth target ms defaultMajor->
  ihParts g target teleCount(nth i canonicalFields defaultExpr)(rp+length fvs)=Some(vs,indices)->
  length xs=rp->ctxNumParams ctx<=rp->
  exists field ds' leaf vs' indices' sub n us' pre,
    ihParts g target teleCount field(rp+length fvs)=Some(vs',indices') /\
    NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)(nth i nds defaultExpr)ds' leaf /\
    (NestedFieldLeaf.Leaf ctx prog leaf sub /\SourceNestedFieldPrefix.Included sub visits /\SourceFieldRootVisits.Included sub visits) /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds')leaf /\
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\
    CallLeafReadback.Origin ctx prog leaf n us' pre /\n=majorInd(nth target ms defaultMajor) /\
    (let image:=RestoredTelescopeSyntax.imagesAfter
      (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
      (hiAt ctx(length prog)+i)vs' in
     indices'=skipn(majorNumParams(nth target ms defaultMajor))(pre++map(replaceFVars image)(getAppArgs leaf)) /\
     targetClassMatch ops envC p tys(majorOpeners(nth target ms defaultMajor))
       (majorLevels(nth target ms defaultMajor))(majorArgs(nth target ms defaultMajor))us'
       (firstn(majorNumParams(nth target ms defaultMajor))(pre++map(replaceFVars image)(getAppArgs leaf)))=ret true) /\
    length vs=length ds' /\
    vs'=RestoredRecursivePath.restoredVars
      (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
      (hiAt ctx(length prog)+i)(rp+length fvs)ds' /\
    map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs') /\
    map eraseFVarTys indices=map eraseFVarTys indices' /\
    SourceFieldCallCore.Result C M H envC model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs') /\
    SourceFieldCallCore.Result C M H envC model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs).
Proof.
  intros owner G prog sigma admitted rd c decl nf x us ds crest kinds nds cur visits checked walk recorded names typed
    fs fit i target teleCount recursive bound rp fvs tail canonicalFields g vs indices opened restored classTie parts prefix np.
  destruct(ClassCanonicalEntry.checked _ _ _ _ _ _ _ _ _ checked)as[val[count rest]].
  cbn[fst snd]in val,count.
  pose proof(NestedPosShape.telescope ops(passEnv q)ctx
    (fun d e w run frame=>SourceNestedReading.normal_frame(passEnv q)oldmodel phi ops normal d e w run frame)_ _ walk)as output.
  cbn[NestedPosShape.TelescopeOutput]in output;rewrite Nat.add_0_r in output.
  destruct(output(SourceNestedReading.at_frame(passEnv q)oldmodel phi _ _ _ typed))as[scopes[scopeCur[kindCount fieldCount]]].
  destruct(openPisAtFvars_vars _ _ _ _ _ opened)as[fvarCount fvarValues].
  assert(size:length fvs=length nds)by lia.
  assert(fieldSize:length fs=length fvs).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cv envC phi _ _ _ fit)as size'.
    rewrite ConstructorFieldInvariants.readFields_length in size';lia. }
  assert(oldFit:HoleMonotonicity.SpineFit(em_cval oldmodel)(passEnv q)phi sigma
    (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))nds)fs).
  { exact(proj2(SourceVisitedFieldExtension.fit C M H(passEnv q)oldmodel envC cv phi ops ctx growth normal
      _ _ _ _ _ _ _ _ walk sigma typed fs)fit). }
  destruct(SourceFieldRootVisits.field C M H(passEnv q)oldmodel phi ops ctx normal _ _ _ _ _ _ _ _ walk sigma typed fs oldFit i bound)
    as[nd[input[kind[sub[selected[kindFound[deriv[included[inputAt element]]]]]]]]].
  pose(entry:=nestCtorNf ctx prog(hiAt ctx(length prog))us ds decl nds cur).
  destruct(SourceClassCallSyntax.checked_at mode fuel env raw rec q static passed envC tys ms classes rd c(decl,nf)x checked
    i target teleCount recursive entry recorded ltac:(unfold entry,nestCtorNf;cbn[nfCtor];rewrite val;reflexivity)
    rp fvs tail canonicalFields opened restored g(rp+length fvs)vs indices classTie parts)
    as[tele[major[fields[field[sv[si[teleSize[classLeaf[restoredEntry[selectedField[canonicalOk[selectedOk other]]]]]]]]]]]].
  destruct(SourceVisitedFieldExtension.retained C M H(passEnv q)oldmodel envC cv phi ops ctx growth normal
    _ _ _ _ _ _ _ _ walk sigma typed fs fit i nd(nth i fs(P.pt C M))selected
    ltac:(apply nth_error_nth';lia))as[retainedType[retainedMember retainedEqual]].
  destruct(SourceCallEntrySemantics.retained C M H envC model ctx own blocks ns phi base xs root frames parameters
    ops(passEnv q)ops envC
    (fun d e w framed run=>SourceNestedReading.normal_frame(passEnv q)oldmodel phi ops normal d e w run framed)owner G prog sigma admitted p tys(nth target ms defaultMajor)tele major nds cur fvs i nd input kind sub rp fs fields field
    (nth i canonicalFields defaultExpr)g target vs indices names(NestedRecordScopes.fields nds _ scopes)
    ltac:(rewrite fieldCount;exact(SourceFramedReading.scope _ _ scopeCur))size selected prefix np fieldSize
    ltac:(intros j hj;destruct(nth_error fvs j)as[v|]eqn:found;[destruct(fvarValues j v found)as[ty eq];exists ty;rewrite eq;reflexivity|apply nth_error_None in found;lia])
    deriv restoredEntry selectedField selectedOk canonicalOk classTie ltac:(rewrite teleSize;exact parts)(SourceNestedReading.at_frame(passEnv q)oldmodel phi _ _ _ inputAt)retainedType retainedMember)
    as[ds'[leaf[vs'[indices'[selectedParts[path[leafFrame[leafKind[occurs[teleLength[vsLength[shape[domains[indexes[result canonicalResult]]]]]]]]]]]]]]].
  assert(fvars:forall z,In z fvs->exists n ty,z=EFVar n ty).
  { intros z inside;apply In_nth_error in inside as[j found];destruct(fvarValues j z found)as[ty equal];exists(rp+j),ty;exact equal. }
  assert(closed:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx prog)).
  { intros j e image;exact(proj2(SourceCallImages.hole_scoped ctx parameters prog
      (SourceAdmittedCallImages.progressive C M H cv envC ctx own blocks ns phi base xs root frames owner G prog sigma admitted)j e image)). }
  pose(image:=RestoredTelescopeSyntax.imagesAfter
    (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs').
  assert(openEntry:openPisAtFvars(length tele)field(rp+length fvs)=Some(vs',replaceFVars image leaf)).
  { rewrite(NestedCallOpening.restored_field _ _ _ _ _ _ _ _ _(NestedRecordScopes.fields nds _ scopes)
      ltac:(rewrite fieldCount;exact(SourceFramedReading.scope _ _ scopeCur))closed size fvars selected restoredEntry selectedField),teleLength.
    rewrite(NestedCallOpening.opened _ _ _ _ _ _ path(SourceFramedReading.scope _ _ leafFrame)).
    - rewrite <-shape;reflexivity.
    - apply NestedCallOpening.images_closed;[exact closed|apply CheckedCallTie.fvars_closed].
      intros z inside;apply fvars;rewrite <-(firstn_skipn i fvs);apply in_or_app;left;exact inside. }
  destruct(CallLeafReadback.arguments ctx prog image leaf sub(CallLeafReadback.staged ctx prog fvs i vs')leafKind occurs)
    as[n[us'[pre[origin[head args]]]]].
  assert(indexShape:indices'=skipn(majorNumParams(nth target ms defaultMajor))(pre++map(replaceFVars image)(getAppArgs leaf))).
  { pose proof selectedParts as indexParts;unfold ihParts in indexParts;rewrite openEntry in indexParts.
    change(Some(vs',skipn(majorNumParams(nth target(genClasses g)defaultMajor))(getAppArgs(replaceFVars image leaf)))=Some(vs',indices'))in indexParts.
    rewrite classTie,args in indexParts;inversion indexParts;reflexivity. }
  destruct(CallParameterOpening.checked _ _ _ _ _ _ _ _ selectedOk(rp+length fvs)vs' _ openEntry)
    as[n'[us''[lvls[head'[majorhead matched]]]]].
  rewrite head in head';injection head' as nameEq levelsEq;subst n' us'';rewrite args in matched.
  assert(named:n=majorInd(nth target ms defaultMajor)).
  { unfold classLeafAt in classLeaf;rewrite majorhead in classLeaf;apply Name_eqb_eq;exact classLeaf. }
  exists field,ds',leaf,vs',indices',sub,n,us',pre;split;[rewrite <-teleSize;exact selectedParts|].
  split;[rewrite(nth_error_nth _ _ defaultExpr selected);exact path|].
  split;[exact(conj leafKind(conj(SourceFieldRootVisits.forest sub visits included)included))|split;[exact leafFrame|split;[exact occurs|split;[exact origin|]]]].
  split;[exact named|split;[exact(conj indexShape matched)|]].
  exact(conj vsLength(conj shape(conj domains(conj indexes(conj result canonicalResult))))).
Qed.
End Visit.
End SourceGeneratedRetainedVisitReading.
Print Assumptions SourceGeneratedRetainedVisitReading.checked.
