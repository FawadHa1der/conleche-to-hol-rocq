(** Actual class matching at its shorter parameter context and the two independently constructed fitted
    parameter frames identify the class frame with its node frame. The
    run supplies family selection, parameter lengths and universe
    agreement; no equality of parameter readings is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping HoleMono SourceClaims
  SourceVariableBindings SourceOpenBindings GeneratedPrefixClosed ClassFormerContext ClassComparisonSemantics
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredLevelSyntax StoredParameterLevels StoredParameterEquality SourceTargetClasses SourceCanonicalClasses
  SourcePosTree SourceNodeRuns SourceNodeList SourceNodeReadback SourceNodeFrameTie SourceNodeAdmissible
  SourceMatchedNodeMetadata ClassComparisonPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMatchedParameterClassFrame.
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
  SourceTargetClasses.frame C M H cv env p out phi base xs c=
    SourceNodeAdmissible.frame C M H cv env ctx ns phi base xs b.
Proof.
  intros walkOps p out tys c ns b base xs t major datum psi positive run matched variables formers openerCount count np sat parameters stack leftSat rightSat.
  destruct(SourceMatchedNodeMetadata.checked_at C M H env ctx cv own presentations cover syntax readings walkOps ops p tys out c ns b phi
    positive run matched)as[recorded[family[member[bound[equal[counts found]]]]]].
  fold datum in recorded,family,bound,counts;fold psi in equal.
  pose proof(StoredContainerCoverage.clauses C M H cv presentations datum recorded)as clause.
  pose(left:=SourceTargetClasses.keyValues C M H cv env p out phi base xs c).
  pose(right:=map(fun e=>interp cv env phi(HoleMonotonicity.consList xs base)(readAt(InductiveBlocks.rulePrefixAt p c)e))
    (map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t)))).
  assert(scoped:Forall(fun e=>fvarRange e<=hiAt ctx(length(SourcePosTree.occurrence t)) /\bvarBound e=0)(keyArgs(SourcePosTree.key t))).
  { apply Forall_forall;intros e inside;destruct(proj1(Forall_forall _ _)(proj2(proj2(proj2 run)))e inside)as[closed[range _]].
    split;[|exact closed].
    destruct(proj1(proj2(proj2 run)))as[same|empty].
    - rewrite same in range;exact range.
    - rewrite empty in range;cbn[length]in range;unfold hiAt in *;lia. }
  assert(rightFrame:SourceNodeAdmissible.frame C M H cv env ctx ns phi base xs b=HoleMonotonicity.consList right base).
  { rewrite(SourceNodeAdmissible.frame_positive C M H cv env ctx ns phi base xs b positive);fold t.
    rewrite(SourceNodeFrameTie.readback_frame C M H TupleExt cv env ctx phi base xs t np parameters stack scoped),count;reflexivity. }
  pose proof(proj1 matched)as outside.
  assert(leftFrame:SourceTargetClasses.frame C M H cv env p out phi base xs c=HoleMonotonicity.consList left base).
  { exact(SourceTargetClasses.outside_frame C M H cv env p out phi base TupleExt xs c outside count). }
  assert(compared:Forall2 SourceComparisonValues.SourceComparisonValues.WeakEq left right).
  { destruct matched as[_[_ compared]];unfold targetClassMatch in compared.
    destruct(UniverseCompare.isEquivList(majorLevels major)(keyLevels(SourcePosTree.key t)))as[[|]|];try discriminate.
    pose proof(ClassComparisonPrefix.parameters C M H env model phi ops infer defeq(majorOpeners major)tys
      (InductiveBlocks.memberNames p)(InductiveBlocks.blockLps p)base xs _ _
      variables formers openerCount sat compared)as readings_equal.
    rewrite count in readings_equal;exact readings_equal. }
  assert(rightCount:forall theta,length right=length(StoredLfpDatum.params datum theta)).
  { intro theta;unfold right;rewrite !length_map,counts;reflexivity. }
  assert(sameCount:length left=length right)by(exact(Forall2_length compared)).
  rewrite family,leftFrame in leftSat;rewrite rightFrame in rightSat.
  pose proof(StoredParameterLevels.checked C M H datum cv clause(signatures datum recorded)(levelSyntax datum recorded)
    (values datum recorded)_(SourceCanonicalClasses.levels env out phi c)psi left base bound equal
    ltac:(rewrite sameCount;apply rightCount)leftSat)as leftSat'.
  assert(same:left=right).
  { exact(StoredParameterEquality.parameters C M H datum cv clause(signatures datum recorded)_ psi base left right bound
      ltac:(rewrite sameCount;apply rightCount)(rightCount psi)leftSat' rightSat compared). }
  rewrite leftFrame,rightFrame,same;reflexivity.
Qed.
Definition checked:=checked_at ops.
End Frame.
End SourceMatchedParameterClassFrame.
Print Assumptions SourceMatchedParameterClassFrame.checked.
