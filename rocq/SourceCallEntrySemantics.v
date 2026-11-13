(** The canonical generated IH is usable at a different matching node
    entry. Both actual K53 runs transport its domains and indices; full
    source admission constructs the selected entry's semantic walk and
    transfers that result back to the canonical generated call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono HoleMono U4Slots
  NestedPosDeriv SourcePosTree StoredLfpDatum SourceFrame SourceClaims SourceFramedReading SourceNestedReading
  SourceNodeAdmissible NestedFieldLeaf SourceCallImages SourceAdmittedCallImages SourceFieldCallCore
  RestoredTelescopeSyntax RestoredRecursivePath NestedCallOpening CallEntryTransfer CallErasedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallEntrySemantics.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity OpenTyping FlatPositivityMono.
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem retained:forall(walkOps:CheckerOps)(walkEnv:Env)(checkOps:CheckerOps)(checkEnv:Env),
  (forall d e nf,SourceFrame.Frame d e->opWhnf walkOps walkEnv d e=ret nf->SourceFrame.Frame d nf)->
  forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cv env ctx own blocks ns phi base xs root owner G prog sigma->
  forall p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field canonical g target vs indices,
  InductiveBlocks.memberNames p=ctxNames ctx->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->Scoped(hiAt ctx(length prog)+length nds)cur->
  length fvs=length nds->nth_error nds i=Some nd->
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  PosD walkOps walkEnv ctx(NestedPositivity.field prog(hiAt ctx(length prog)+i)0 e kind nd)trees->
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 checkOps checkEnv p tys mc tele major field=ret true->
  targetK53 checkOps checkEnv p tys mc tele major canonical=ret true->nth target(genClasses g)defaultMajor=mc->
  ihParts g target(length tele)canonical(rp+length fvs)=Some(vs,indices)->
  SourceFrame.Frame(hiAt ctx(length prog)+i)e->
  TypeAt cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(hiAt ctx(length prog)+i)nd->
  nth i fs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(readAt(hiAt ctx(length prog)+i)nd)->
  exists ds leaf vs' indices',
    ihParts g target(length tele)field(rp+length fvs)=Some(vs',indices') /\
    NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf /\NestedFieldLeaf.Leaf ctx prog leaf trees /\
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\
    length tele=length ds /\length vs=length ds /\
    vs'=RestoredRecursivePath.restoredVars
      (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
      (hiAt ctx(length prog)+i)(rp+length fvs)ds /\
    map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs') /\
    map eraseFVarTys indices=map eraseFVarTys indices' /\
    SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs') /\
    SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs).
Proof.
  intros walkOps walkEnv checkOps checkEnv normalFrame owner G prog sigma admitted p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field canonical g target vs indices
    names scopes scoped count selected prefix params fieldcount vars deriv restored chosen accepted canonical_ok cls parts framed typed element.
  destruct(CallEntryTransfer.checked checkOps checkEnv p tys mc tele major canonical field canonical_ok accepted g target
    (rp+length fvs)vs indices cls parts)as[vs'[indices'[selected_parts[lengths[domains index_equal]]]]].
  assert(fvars:forall x,In x fvs->exists n ty,x=EFVar n ty).
  { intros x inside;apply In_nth_error in inside as[j found].
    assert(bound:j<length fvs)by(apply nth_error_Some;rewrite found;discriminate).
    destruct(vars j bound)as[ty equal];rewrite found in equal;inversion equal;exists(rp+j),ty;reflexivity. }
  assert(closed:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx prog)).
  { intros j h image;exact(proj2(SourceCallImages.hole_scoped ctx parameters prog
      (SourceAdmittedCallImages.progressive C M H cv env ctx own blocks ns phi base xs root frames owner G prog sigma admitted)j h image)). }
  destruct(NestedCallOpening.checked_at walkOps walkEnv checkOps checkEnv p tys mc tele major ctx prog nds cur fvs i nd e kind trees
    normalFrame
    names scopes scoped closed count fvars selected deriv framed
    fields field restored chosen accepted g target(rp+length fvs)vs' indices' selected_parts)
    as[ds[leaf[path[leaf_frame[leafkind[occurs[telecount[vscount[shape[tied leaf_tie]]]]]]]]]].
  assert(result:SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs')).
  { apply(SourceFieldCallCore.retained C M H env model ctx own blocks ns phi base xs root frames parameters
      owner G prog sigma admitted i rp fvs fs nd ds leaf(map fvarTypeD vs')prefix params fieldcount).
    - rewrite count;apply Nat.lt_le_incl;apply nth_error_Some;rewrite selected;discriminate.
    - exact vars.
    - exact path.
    - exact(SourceFramedReading.scope _ _ leaf_frame).
    - rewrite length_map,vscount;reflexivity.
    - exact tied.
    - exact typed.
    - exact element. }
  exists ds,leaf,vs',indices'.
  split;[exact selected_parts|split;[exact path|split;[exact leaf_frame|split;[exact leafkind|split;[exact occurs|]]]]].
  split;[exact telecount|split;[lia|split;[exact shape|split;[exact domains|split;[exact index_equal|split;[exact result|]]]]]].
  apply(CallErasedReading.result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs')(map fvarTypeD vs)
    (eq_sym domains)result).
Qed.
Theorem checked_at:forall(checkOps:CheckerOps)(checkEnv:Env)owner G prog sigma,
  SourceNodeAdmissible.Val C M H cv env ctx own blocks ns phi base xs root owner G prog sigma->
  forall p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field canonical g target vs indices,
  InductiveBlocks.memberNames p=ctxNames ctx->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->Scoped(hiAt ctx(length prog)+length nds)cur->
  length fvs=length nds->nth_error nds i=Some nd->
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  PosD ops env ctx(NestedPositivity.field prog(hiAt ctx(length prog)+i)0 e kind nd)trees->
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 checkOps checkEnv p tys mc tele major field=ret true->
  targetK53 checkOps checkEnv p tys mc tele major canonical=ret true->nth target(genClasses g)defaultMajor=mc->
  ihParts g target(length tele)canonical(rp+length fvs)=Some(vs,indices)->
  SourceFramedReading.At env model phi(HoleMonotonicity.consList(firstn i fs)sigma)(hiAt ctx(length prog)+i)e->
  nth i fs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(readAt(hiAt ctx(length prog)+i)e)->
  exists ds leaf vs' indices',
    ihParts g target(length tele)field(rp+length fvs)=Some(vs',indices') /\
    NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf /\NestedFieldLeaf.Leaf ctx prog leaf trees /\
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\
    length tele=length ds /\length vs=length ds /\
    vs'=RestoredRecursivePath.restoredVars
      (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
      (hiAt ctx(length prog)+i)(rp+length fvs)ds /\
    map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs') /\
    map eraseFVarTys indices=map eraseFVarTys indices' /\
    SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs') /\
    SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs).
Proof.
  intros checkOps checkEnv owner G prog sigma admitted p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field canonical g target vs indices
    names scopes scoped count selected prefix params fieldcount vars deriv restored chosen accepted canonical_ok cls parts typed element.
  destruct(CallEntryTransfer.checked checkOps checkEnv p tys mc tele major canonical field canonical_ok accepted g target
    (rp+length fvs)vs indices cls parts)as[vs'[indices'[selected_parts[lengths[domains index_equal]]]]].
  assert(fvars:forall x,In x fvs->exists n ty,x=EFVar n ty).
  { intros x inside;apply In_nth_error in inside as[j found].
    assert(bound:j<length fvs)by(apply nth_error_Some;rewrite found;discriminate).
    destruct(vars j bound)as[ty equal];rewrite found in equal;inversion equal;exists(rp+j),ty;reflexivity. }
  assert(closed:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx prog)).
  { intros j h image;exact(proj2(SourceCallImages.hole_scoped ctx parameters prog
      (SourceAdmittedCallImages.progressive C M H cv env ctx own blocks ns phi base xs root frames owner G prog sigma admitted)j h image)). }
  destruct(NestedCallOpening.checked_at ops env checkOps checkEnv p tys mc tele major ctx prog nds cur fvs i nd e kind trees
    (fun d x w framed run=>SourceNestedReading.normal_frame env model phi ops normal d x w run framed)
    names scopes scoped closed count fvars selected deriv(SourceNestedReading.at_frame env model phi _ _ _ typed)
    fields field restored chosen accepted g target(rp+length fvs)vs' indices' selected_parts)
    as[ds[leaf[path[leaf_frame[leafkind[occurs[telecount[vscount[shape[tied leaf_tie]]]]]]]]]].
  assert(result:SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs')).
  { apply(SourceFieldCallCore.checked C M H env model ctx own blocks ns phi base xs root ops normal frames parameters
      owner G prog sigma admitted i rp fvs fs e kind nd 0 trees ds leaf(map fvarTypeD vs')prefix params fieldcount).
    - rewrite count;apply Nat.lt_le_incl;apply nth_error_Some;rewrite selected;discriminate.
    - exact vars.
    - exact deriv.
    - exact path.
    - exact(SourceFramedReading.scope _ _ leaf_frame).
    - rewrite length_map,vscount;reflexivity.
    - exact tied.
    - exact typed.
    - exact element. }
  exists ds,leaf,vs',indices'.
  split;[exact selected_parts|split;[exact path|split;[exact leaf_frame|split;[exact leafkind|split;[exact occurs|]]]]].
  split;[exact telecount|split;[lia|split;[exact shape|split;[exact domains|split;[exact index_equal|split;[exact result|]]]]]].
  apply(CallErasedReading.result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs')(map fvarTypeD vs)
    (eq_sym domains)result).
Qed.
Definition checked:=checked_at ops env.
End Calls.
End SourceCallEntrySemantics.
Print Assumptions SourceCallEntrySemantics.checked.
