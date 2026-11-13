(** At the computed true valuation, both executed K53 checks transport
    the retained field-call reading to the canonical generated entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono HoleMono U4Slots
  NestedPosDeriv SourcePosTree StoredLfpDatum SourceFrame SourceClaims SourceFramedReading SourceNestedReading
  SourceNodeAdmissible NestedFieldLeaf SourceCallImages SourceAdmittedCallImages SourceFieldCallCore
  SourceNodeValuation SourceTrueFieldCall RestoredTelescopeSyntax RestoredRecursivePath NestedCallOpening CallEntryTransfer CallErasedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrueCallEntry.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity OpenTyping FlatPositivityMono.
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation cv:=(em_cval model).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem retained:forall(walkOps:CheckerOps)(walkEnv:Env)(checkOps:CheckerOps)(checkEnv:Env),
  (forall d e nf,SourceFrame.Frame d e->opWhnf walkOps walkEnv d e=ret nf->SourceFrame.Frame d nf)->
  forall prog,SourceCallImages.Progressive ctx prog->
  let sigma:=SourceNodeValuation.trueVal C M H cv env phi ctx base xs prog in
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
  intros walkOps walkEnv checkOps checkEnv normalFrame prog progressive sigma p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field canonical g target vs indices
    names scopes scoped count selected prefix params fieldcount vars deriv restored chosen accepted canonical_ok cls parts framed typed element.
  destruct(CallEntryTransfer.checked checkOps checkEnv p tys mc tele major canonical field canonical_ok accepted g target
    (rp+length fvs)vs indices cls parts)as[vs'[indices'[selected_parts[lengths[domains index_equal]]]]].
  assert(fvars:forall x,In x fvs->exists n ty,x=EFVar n ty).
  { intros x inside;apply In_nth_error in inside as[j found].
    assert(bound:j<length fvs)by(apply nth_error_Some;rewrite found;discriminate).
    destruct(vars j bound)as[ty equal];rewrite found in equal;inversion equal;exists(rp+j),ty;reflexivity. }
  assert(closed:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx prog)).
  { intros j h image;exact(proj2(SourceCallImages.hole_scoped ctx parameters prog
      progressive j h image)). }
  destruct(NestedCallOpening.checked_at walkOps walkEnv checkOps checkEnv p tys mc tele major ctx prog nds cur fvs i nd e kind trees
    normalFrame
    names scopes scoped closed count fvars selected deriv framed
    fields field restored chosen accepted g target(rp+length fvs)vs' indices' selected_parts)
    as[ds[leaf[path[leaf_frame[leafkind[occurs[telecount[vscount[shape[tied leaf_tie]]]]]]]]]].
  assert(result:SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs')).
  { apply(SourceTrueFieldCall.retained C M H env model ctx phi base xs parameters
      prog progressive i rp fvs fs nd ds leaf(map fvarTypeD vs')prefix params fieldcount).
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
End Calls.
End SourceTrueCallEntry.
Print Assumptions SourceTrueCallEntry.retained.
