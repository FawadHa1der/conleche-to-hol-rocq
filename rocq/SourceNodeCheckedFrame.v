(** The actual targetClassMatch establishes the class/node frame tie.
    The two stored parameter fits upgrade conditional defeq to full
    equality even at proof-valued parameters; read-back then identifies
    the exact computed node frame. No parameter-equality premise remains. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping HoleMono
  SourceClaims SourceVariableBindings SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSignature
  SourcePosTree SourceNodeReadback SourceNodeList SourceNodeMatch SourceNodeFrameTie SourceTargetClasses
  ClassFormerContext ClassComparisonSemantics StoredParameterEquality.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeCheckedFrame.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem checked:forall p out formerTys c t base xs datum member psi,
  let major:=SourceTargetClasses.major out c in
  let left:=SourceTargetClasses.keyValues C M H cval env p out phi base xs c in
  let right:=map(fun e=>interp cval env phi(HoleMonotonicity.consList xs base)(readAt(InductiveBlocks.rulePrefixAt p c)e))
    (map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t)))in
  SourceNodeMatch.Matches ops env p formerTys ctx major t->
  SourceOpenBindings.Bound(majorOpeners major)->
  ClassFormerContext.Signatures env(InductiveBlocks.blockLps p)(InductiveBlocks.memberNames p)formerTys->
  length(majorOpeners major)=InductiveBlocks.rulePrefixAt p c->length xs=InductiveBlocks.rulePrefixAt p c->
  ctxNumParams ctx<=length xs->
  Sat cval env phi(SourceVariableBindings.ContextOf(majorOpeners major))(HoleMonotonicity.consList xs base)->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack(SourcePosTree.occurrence t)->
  Forall(fun e=>fvarRange e<=hiAt ctx(length(SourcePosTree.occurrence t)) /\bvarBound e=0)(keyArgs(SourcePosTree.key t))->
  StoredLfpDatum.Clause C M H datum cval->StoredFormerSignature.Holds C M H datum cval->member<StoredLfpDatum.members datum->
  length left=length(StoredLfpDatum.params datum psi)->length right=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList left base)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList right base)->
  SourceTargetClasses.frame C M H cval env p out phi base xs c=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t.
Proof.
  intros p out formerTys c t base xs datum member psi major left right
    matched variables signatures openers prefix np sat parameters stack scoped clause signature bound nl nr sl sr.
  destruct matched as[none[group run]].
  unfold targetClassMatch in run;destruct(UniverseCompare.isEquivList(majorLevels major)(keyLevels(SourcePosTree.key t)))as[[|]|];
    try discriminate.
  pose proof(ClassComparisonSemantics.parameters env model phi ops infer defeq
    (majorOpeners major)formerTys(InductiveBlocks.memberNames p)(InductiveBlocks.blockLps p)
    (HoleMonotonicity.consList xs base)variables signatures sat _ _ run)as compared.
  rewrite openers in compared.
  assert(equal:left=right).
  { apply(StoredParameterEquality.parameters C M H datum cval clause signature member psi base left right bound nl nr sl sr).
    exact compared. }
  apply(SourceNodeFrameTie.class_frame C M H TupleExt cval env ctx phi base xs p out c t none prefix np parameters stack scoped).
  exact equal.
Qed.
End Checked.
End SourceNodeCheckedFrame.
Print Assumptions SourceNodeCheckedFrame.checked.
