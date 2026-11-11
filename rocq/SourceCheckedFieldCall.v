(** The actual K53 and ihParts runs discharge the semantic call-walk
    syntax premises. Full node admission derives both safe substitution
    images and valuation agreement, and the source normalization theorem
    supplies the actual field's type and value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono HoleMono U4Slots
  NestedPosDeriv SourcePosTree StoredLfpDatum SourceFrame SourceClaims SourceFramedReading SourceNestedReading
  SourceNodeAdmissible NestedFieldLeaf SourceCallImages SourceAdmittedCallImages SourceFieldCallCore
  RestoredTelescopeSyntax NestedCallOpening.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckedFieldCall.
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
Theorem checked:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cv env ctx own blocks ns phi base xs root owner G prog sigma->
  forall p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field g target vs indices,
  InductiveBlocks.memberNames p=ctxNames ctx->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->Scoped(hiAt ctx(length prog)+length nds)cur->
  length fvs=length nds->nth_error nds i=Some nd->
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  PosD ops env ctx(NestedPositivity.field prog(hiAt ctx(length prog)+i)0 e kind nd)trees->
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 ops env p tys mc tele major field=ret true->
  ihParts g target(length tele)field(rp+length fvs)=Some(vs,indices)->
  SourceFramedReading.At env model phi(HoleMonotonicity.consList(firstn i fs)sigma)(hiAt ctx(length prog)+i)e->
  nth i fs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(readAt(hiAt ctx(length prog)+i)e)->
  exists ds leaf,NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf /\NestedFieldLeaf.Leaf ctx prog leaf trees /\
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\length tele=length ds /\length vs=length ds /\
    SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs).
Proof.
  intros owner G prog sigma admitted p tys mc tele major nds cur fvs i nd e kind trees rp fs fields field g target vs indices
    names scopes scoped count selected prefix params fieldcount vars deriv restored chosen accepted parts typed element.
  assert(fvars:forall x,In x fvs->exists n ty,x=EFVar n ty).
  { intros x inside;apply In_nth_error in inside as[j found].
    assert(bound:j<length fvs)by(apply nth_error_Some;rewrite found;discriminate).
    destruct(vars j bound)as[ty equal];rewrite found in equal;inversion equal;exists(rp+j),ty;reflexivity. }
  assert(closed:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx prog)).
  { intros j h image;exact(proj2(SourceCallImages.hole_scoped ctx parameters prog
      (SourceAdmittedCallImages.progressive C M H cv env ctx own blocks ns phi base xs root frames owner G prog sigma admitted)j h image)). }
  destruct(NestedCallOpening.checked ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees
    (fun d x w framed run=>SourceNestedReading.normal_frame env model phi ops normal d x w run framed)
    names scopes scoped closed count fvars selected deriv(SourceNestedReading.at_frame env model phi _ _ _ typed)
    fields field restored chosen accepted g target(rp+length fvs)vs indices parts)
    as[ds[leaf[path[leaf_frame[leafkind[occurs[telecount[vscount[shape[tied leaf_tie]]]]]]]]]].
  exists ds,leaf;split;[exact path|split;[exact leaf_frame|split;[exact leafkind|split;[exact occurs|split;[exact telecount|split;[exact vscount|]]]]]].
  apply(SourceFieldCallCore.checked C M H env model ctx own blocks ns phi base xs root ops normal frames parameters
    owner G prog sigma admitted i rp fvs fs e kind nd 0 trees ds leaf(map fvarTypeD vs)prefix params fieldcount).
  - rewrite count;apply Nat.lt_le_incl;apply nth_error_Some;rewrite selected;discriminate.
  - exact vars.
  - exact deriv.
  - exact path.
  - exact(SourceFramedReading.scope _ _ leaf_frame).
  - rewrite length_map,vscount;reflexivity.
  - exact tied.
  - exact typed.
  - exact element.
Qed.
End Calls.
End SourceCheckedFieldCall.
Print Assumptions SourceCheckedFieldCall.checked.
