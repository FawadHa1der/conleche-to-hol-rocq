(** Computed finite ownership supplies the semantic owner facts used by
    node admission: strict rank, exact stack suffix, parameter-frame tie
    and stored fibre. Node parameter fits and frames come from the full
    source positivity/context induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockPositivity
  OpenTyping HoleMono SpineModel TupleTower SourceFrame GeneratedPrefixClosed NestedSubstitutionReading NestedPosDeriv
  StoredLfpDatum StoredFormerSyntax StoredFormerLevels StoredConstructorReading StoredContainerCoverage StoredGroupCoordinates
  SourcePosTree SourceNodeRuns SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeOwners SourceNodeCoordinates
  SourceNodeHolePosition SourceNodeHoleLeaf SourceNodeOwnerFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeOwnerFacts.
Import BlockPositivity NestedPositivity OpenTyping.
Section Facts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Variables(ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis parents:SourceNodeOwners.ParentPtrs ns par.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis fits:forall t,In t ns->StoredLfpDatum.ParameterSat C M H
  (SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
  (UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
  (SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Hypothesis count:ctxNumParams ctx<=length xs.
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem checked:forall b,0<b->b<=length ns->forall i h,
  let prog:=SourcePosTree.ancestor(SourceNodeOwners.entry ns b)in
  let o:=SourceNodeOwners.owner ns par b i in
  let t:=SourceNodeOwners.entry ns o in
  let datum:=SourceNodeList.datum own blocks env ns o in
  let psi:=SourceNodeList.levels env ns phi o in
  let rho:=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t in
  let m:=StoredGroupCoordinates.index datum(keyName(holeKey h))in
  SourceNodeReadback.ClosedStack prog->nth_error(rev prog)i=Some h->
  0<o /\o<=length ns /\SourcePosTree.depth ns o<SourcePosTree.depth ns b /\In h(SourceNodeOwners.group ctx t) /\
  (exists extra middle,prog=extra++h::(middle++SourcePosTree.ancestor t) /\length(middle++SourcePosTree.ancestor t)=i) /\
  HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length prog))(trueVal prog)(keyArgs(holeKey h)))
    (fun j=>trueVal prog(j+hiAt ctx(length prog)))=rho /\
  m<StoredLfpDatum.members datum /\forall is,
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)is->
  SpineModel.apps(trueVal prog(hiAt ctx(length prog)-1-hiAt ctx i))is=
    P.app C M(StoredLfpDatum.carrier C M H datum psi rho m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is).
Proof.
  intros b positive bound i h prog o t datum psi rho m closed found.
  destruct(SourceNodeOwners.found ops env ctx ns par runs parents(S b)b ltac:(lia)positive bound i h found)
    as[opos[obound[member[height[before[extra suffix]]]]]].
  fold o in opos,obound,member,height,before,suffix;fold t in member,height,before,suffix;fold prog in suffix.
  assert(listed:In t ns)by(exact(SourceNodeOwners.entry_in ns o opos obound)).
  pose proof(proj1(Forall_forall _ _)runs t listed)as run.
  assert(ancestor:exists prefix,prog=prefix++SourcePosTree.ancestor t).
  { exists(extra++rev(SourceNodeOwners.group ctx t));rewrite <-app_assoc;exact suffix. }
  split;[exact opos|split;[exact obound|split]].
  - exact(SourceNodeCoordinates.owner_depth ops env ctx ns par runs parents b positive bound i h found).
  - split;[exact member|split].
    + exact(SourceNodeHolePosition.owner_suffix NestHole prog(SourcePosTree.ancestor t)i h found before ancestor).
    + split.
      * exact(SourceNodeOwnerFrame.reading C M H TupleExt cval env ctx phi base xs ops t prog h run count ancestor member(frames t listed)).
      * unfold m,datum,psi;rewrite(SourceNodeCoordinates.datum V own blocks env ns o opos),(SourceNodeCoordinates.levels env ns phi o opos).
        exact(SourceNodeHoleLeaf.reading C M H TupleExt env model ctx own presentations cover syntax readings levels
          ops t phi base xs prog i h run count parameters closed found before ancestor member(frames t listed)(fits t listed)).
Qed.
End Facts.
End SourceNodeOwnerFacts.
Print Assumptions SourceNodeOwnerFacts.checked.
