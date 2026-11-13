(** Raw fitted index lists are preserved between a matched returned class
    and its executed node. Exact family/member/frame equality and pointwise
    universe reading preserve lists even when their Prop tuples are erased. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping HoleMono SourceClaims
  SourceVariableBindings SourceOpenBindings GeneratedPrefixClosed ClassFormerContext ClassComparisonSemantics
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredLevelSyntax StoredParameterLevels StoredParameterEquality SourceTargetClasses SourceCanonicalClasses
  SourcePosTree SourceNodeRuns SourceNodeList SourceNodeReadback SourceNodeFrameTie SourceNodeAdmissible
  SourceMatchedNodeMetadata SourceMatchedParameterClassFrame StoredClassFamily StoredUniverseReading StoredUniverseCarrier GeneratedClassRecursorValue.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMatchedParameterClassIndex.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cv:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cv.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cv presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cv datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cv.
Hypothesis levelSyntax:forall datum,In datum blocks->StoredLevelSyntax.Holds datum.
Hypothesis values:forall datum,In datum blocks->forall n phi psi,(forall p,phi p=psi p)->
  StoredLfpDatum.frozenValues datum n phi=StoredLfpDatum.frozenValues datum n psi.
Variables(phi:Name->nat)(ops:CheckerOps).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem checked_at:forall (walkOps:CheckerOps)p out tys c ns b base xs,
  let t:=SourceNodeOwners.SourceNodeOwners.entry ns b in
  let major:=SourceTargetClasses.major out c in
  let datum:=SourceNodeAdmissible.datum env own blocks ns b in
  let psi:=SourceNodeAdmissible.levels env ns phi b in
  0<b->SourceNodeRuns.Runs walkOps env ctx t->SourceNodeMatch.SourceNodeMatch.Matches ops env p tys ctx major t->
  SourceOpenBindings.Bound(majorOpeners major)->ClassFormerContext.Signatures env
    (InductiveBlocks.blockLps p)(InductiveBlocks.memberNames p)tys->
  length(majorOpeners major)<=length xs->length xs=InductiveBlocks.rulePrefixAt p c->
  ctxNumParams ctx<=length xs->
  Sat cv env phi(SourceVariableBindings.ContextOf(majorOpeners major))(HoleMonotonicity.consList(firstn(length(majorOpeners major))xs)base)->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack(SourcePosTree.occurrence t)->
  StoredLfpDatum.ParameterSat C M H(SourceCanonicalClasses.datum own blocks env out c)
    (SourceCanonicalClasses.levels env out phi c)(SourceTargetClasses.frame C M H cv env p out phi base xs c)->
  StoredLfpDatum.ParameterSat C M H datum psi(SourceNodeAdmissible.frame C M H cv env ctx ns phi base xs b)->
  HoleMonotonicity.SpineFit cv env phi base(SourceTargetClasses.prefixDomains p out c)xs->
  let m:=SourceNodeAdmissible.component env own blocks ns b(majorInd major)in
  let frame:=SourceNodeAdmissible.frame C M H cv env ctx ns phi base xs b in
  forall is,GeneratedClassRecursorValue.indexFit C M H own blocks cv env p out phi base xs c is <->
    SourceNodeAdmissible.indexFit C M H cv env ctx own blocks ns phi base xs b m is.
Proof.
  intros walkOps p out tys c ns b base xs t major datum psi positive run matched variables formers openerCount count np sat parameters stack leftSat rightSat prefix m frame.
  pose proof(SourceMatchedParameterClassFrame.checked_at C M H TupleExt env model ctx own presentations cover syntax readings signatures levelSyntax values
    phi ops infer defeq walkOps p out tys c ns b base xs positive run matched variables formers openerCount count np sat parameters stack leftSat rightSat)as frameEqual.
  destruct(SourceMatchedNodeMetadata.checked_at C M H env ctx cv own presentations cover syntax readings walkOps ops p tys out c ns b phi
    positive run matched)as[recorded[family[member[bound[equal rest]]]]].
  fold datum in recorded,family,bound;fold psi in equal;fold m in member,bound;fold frame in frameEqual,rightSat.
  intro is;unfold GeneratedClassRecursorValue.indexFit,SourceNodeAdmissible.indexFit.
  change(HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues(SourceCanonicalClasses.datum own blocks env out c))
    (StoredLfpDatum.frozenEnv(SourceCanonicalClasses.datum own blocks env out c))(SourceCanonicalClasses.levels env out phi c)
    (SourceTargetClasses.frame C M H cv env p out phi base xs c)
    (StoredLfpDatum.indexFields(SourceCanonicalClasses.datum own blocks env out c)
      (SourceCanonicalClasses.member own blocks env p out c)(SourceCanonicalClasses.levels env out phi c))is <->
    HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi frame
      (StoredLfpDatum.indexFields datum m psi)is).
  unfold ST in *;rewrite family,frameEqual,member.
  change(HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (SourceCanonicalClasses.levels env out phi c)frame
    (StoredLfpDatum.indexFields datum m(SourceCanonicalClasses.levels env out phi c))is <->
    HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi frame
      (StoredLfpDatum.indexFields datum m psi)is).
  rewrite(StoredLevelSyntax.index_fields datum _ _(levelSyntax datum recorded _ _ equal)m).
  exact(StoredUniverseReading.spine C M H datum(values datum recorded)
    (SourceCanonicalClasses.levels env out phi c)psi equal(StoredLfpDatum.indexFields datum m psi)frame is).
Qed.
Definition checked:=checked_at ops.
End Frame.
End SourceMatchedParameterClassIndex.
Print Assumptions SourceMatchedParameterClassIndex.checked.
