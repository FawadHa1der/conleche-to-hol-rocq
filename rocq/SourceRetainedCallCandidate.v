(** A fixed retained leaf works at every admitted candidate valuation.
    The path and its restored telescope are selected before the candidate;
    no exchange of existential node choice and universal admission is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc CtorReturn FieldInvariants
  NestedPosDeriv NestedTelescopeLengths NestedFieldLeaf NestedCallPath SourcePosTree SourceFrame
  SourceClaims SourceFramedReading StoredLfpDatum SourceNodeAdmissible SourceModelExtension
  SourceVisitedFieldExtension SourceFieldCallCore RestoredTelescopeSyntax RestoredRecursivePath CallOpenedTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRetainedCallCandidate.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono NestedPositivity RestoredTelescopeSyntax.
Section Candidate.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(envI:Env)(old:EnvModel envI)(envC:Env)(model:EnvModel envC)(ops:CheckerOps)(ctx:NestCtx)
  (own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(ns:list PosTree)
  (phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis growth:SourceModelExtension.Holds envI(em_cval old)envC(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops envI d e=ret nf->SourceClaims.Red envI old phi d e nf.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem checked:forall prog nf crest kinds nds cur visits,
  PosD ops envI ctx(tele prog(hiAt ctx(length prog))nf 0 crest kinds nds cur)visits->
  forall i nd ds leaf,nth_error nds i=Some nd->
  NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf->
  SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf->
  forall declared rp fvs tail,openPisAtFvars nf declared rp=Some(fvs,tail)->
  length xs=rp->ctxNumParams ctx<=rp->
  let vs:=RestoredRecursivePath.restoredVars
    (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)(rp+length fvs)ds in
  forall owner G sigma fs,
  SourceNodeAdmissible.Val C M H(em_cval model)envC ctx own blocks ns phi base xs root owner G prog sigma->
  SourceFramedReading.At envI old phi sigma(hiAt ctx(length prog))crest->
  HoleMonotonicity.SpineFit(em_cval model)envC phi sigma
    (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))nds)fs->
  SourceFieldCallCore.Result C M H envC model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs).
Proof.
  intros prog nf crest kinds nds cur visits walk i nd ds leaf selected path leafFrame declared rp fvs tail
    opened prefix count vs owner G sigma fs admitted typed fit.
  pose proof(NestedTelescopeLengths.lengths ops envI ctx _ _ walk)as lengths.
  cbn[NestedTelescopeLengths.Lengths]in lengths.
  destruct(openPisAtFvars_vars _ _ _ _ _ opened)as[fvarCount fvarValues].
  assert(fieldSize:length fs=length fvs).
  { pose proof(ConstructorReturnReading.spineFit_length V ST(em_cval model)envC phi _ _ _ fit)as size.
    rewrite ConstructorFieldInvariants.readFields_length in size;lia. }
  assert(before:i<length fvs).
  { pose proof(nth_error_Some nds i)as bound;rewrite selected in bound;assert(i<length nds)by(apply bound;discriminate);lia. }
  destruct(SourceVisitedFieldExtension.retained C M H envI old envC(em_cval model)phi ops ctx growth normal
    _ _ _ _ _ _ _ _ walk sigma typed fs fit i nd(nth i fs(P.pt C M))selected
    ltac:(apply nth_error_nth';lia))as[fieldType[element equal]].
  apply(SourceFieldCallCore.retained C M H envC model ctx own blocks ns phi base xs root frames parameters
    owner G prog sigma admitted i rp fvs fs nd ds leaf(map fvarTypeD vs)prefix count fieldSize ltac:(lia)).
  - intros j bound;destruct(nth_error fvs j)as[v|]eqn:found.
    + destruct(fvarValues j v found)as[ty shape];exists ty;rewrite shape;reflexivity.
    + apply nth_error_None in found;lia.
  - exact path.
  - exact(SourceFramedReading.scope _ _ leafFrame).
  - rewrite length_map;unfold vs;rewrite RestoredRecursivePath.restoredVars_length;reflexivity.
  - intros j a w left right;rewrite nth_error_map in right.
    destruct(nth_error vs j)as[v|]eqn:found;try discriminate;inversion right;subst w.
    exact(CallOpenedTelescope.selected ctx prog fvs i(rp+length fvs)ds
      ltac:(lia)(proj2(NestedCallPath.path_telescope _ _ _ _ _ _ path))j a v left found).
  - exact fieldType.
  - exact element.
Qed.
End Candidate.
End SourceRetainedCallCandidate.
Print Assumptions SourceRetainedCallCandidate.checked.
