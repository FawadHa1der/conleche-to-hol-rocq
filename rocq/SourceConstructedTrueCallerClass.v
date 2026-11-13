(** Fixed caller visits are retained by their actual returned class.
    Constructor lookup order and the executed class filter supply the
    source entry used by every subsequent candidate evaluation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor BlockRecCheck NestedPosDeriv CoreKnot BlockHoleFacts BlockCheckedFrames
  NestedConstructorConstruction NestedStoredDatum NestedPassFacts SourceSignedFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceReflectedNodeContexts
  SourceSignedContext StoredPresentationVisibility SourceNodeReadyMotive SourceForestReadiness
  SourceNodeContextMotive SourceNodeReadback SourceNodeValuation SourcePosTree SourceStackBindings
  SourceIndependentContextReflection SourcePassVisitForest SourceVariableBindings
  InstalledMinorConstructor OpenSyntaxFacts GeneratedPrefixClosed AcceptedBlockFrames SourceKnot
  SourceRecursorWitness HoleMono FlatTeleAcc StoredLfpDatum StoredContainerCoverage
  SourceConstructedTrueContexts SourceReflectedTrueParameters SourceConstructedNodeData SourceExecutedNodeRuns
  SourceNodeList SourceNodeParameterExtension LevelCompare SourceNodeRuns SourceFrame SourceNodeAdmission
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop
  SourceConstructedCallerVisit SourceConstructedOutsideEntries SourceConstructedOwnEntries SourceConstructedClassCoordinates SourceConstructedOwnExecution SourceOwnClassRecords SourceNodeClassRecords SourceReturnedClassRows SourceReturnedOwnMetadata SourceConstructedRootCandidate SourceConstructedOutsideCandidate SourceConstructedNodeAdmission SourceDirectCallee
  SourceExecutedNodeScopes SourceNodeScopes NestedRootData NestedVisitRoots NestedVisitOrder StoredConstructorReading SourceNodeCoordinates
  SourceExecutedCallVisit SourceModelExtension SourceClaims ConstructorFieldDomains CtorReturn FieldInvariants
  SourceConstructedCallFacts SourceCallDirectTarget SourceReturnedClassCoverage CallLeafReadback NestedFieldLeaf
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
From ConLeche Require Import SourceConstructedFullCaller SourceCallImages SourceConstructedTrueValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedTrueCallerClass.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)(passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation allBlocks:=(SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentPresentations:=(StoredPresentationVisibility.presentations C M H envC(em_cval middle)
  (SourceSignedContext.recorded C M H _ _ _ currentSigned)).
Local Definition actual:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Proof. rewrite <-(SourceConstructedCallFacts.parameters C M H env old mode fuel decl raw q out result);exact facts. Defined.
Theorem checked:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  NestedPosRecords.NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees->
  let ns:=SourcePosTree.forest trees in let par:=SourceNodeParents.pointers trees in
  let datum:=SourceNodeAdmissible.datum envC own allBlocks ns in let psi:=SourceNodeAdmissible.levels envC ns phi in
  let frame:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs in
  forall c b,c<length recs->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs ns c b->
  let m:=SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c))in
  forall j,j<StoredLfpDatum.constructorCount(datum b)m->
  forall idx fs,StoredLfpDatum.Fits C M H(datum b)(psi b)(frame b)(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))idx m j fs->
  exists prog cv nf us ds crest kinds fields res visits depth,
    depth=hiAt ctx(length prog) /\
    nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf) /\
    NestedPositivity.PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx(NestedPositivity.tele prog depth nf 0 crest kinds fields res)visits /\
    In(nestCtorNf ctx prog depth us ds cv fields res)(majorNfs(SourceTargetClasses.major recs c)) /\
    (forall t,In t visits->b=0 \/In t(SourcePosTree.children(SourceNodeOwners.entry ns b))) /\
    (forall t,In t visits->In t ns) /\
    (b=0->prog=[]) /\SourceNodeReadback.ClosedStack prog /\SourceCallImages.Progressive ctx prog /\
    let sigma:=SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs prog in
    SourceFramedReading.SourceFramedReading.At(passEnv q)first phi sigma depth crest /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi sigma(FlatTelescopeAccessibility.readFields depth fields)fs /\
    SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root
      (SourceDirectCallee.walkOwner ns par b)(fun _ _ _ _=>True)prog sigma.
Proof.
  intros phi base xs trees prefixFit execution recorded ns par datum psi frame c b cb related m j ctorBound idx fs fitted.
  destruct(SourceConstructedClassCoordinates.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts trees c b execution cb related)
    as[bound[member[coordinate classMember]]].
  destruct(SourceConstructedFullCaller.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution recorded
    b bound m member j ctorBound idx fs fitted)
    as(prog & cv & nf & us & ds & crest & kinds & fields & res & visits & depth & depthEq & walk & inTable & direct & inForest & empty & closed & progressive & provenance & crestAt & fieldFit).
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
    as[target[targetBound[targetAt[row[inClasses targetMember]]]]].
  assert(selected:nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)).
  { destruct provenance as[[zero[levels[params[d[datumAt[sourceCv arity]]]]]]|[positive[levels[params[stack entry]]]]].
    - subst b.
      destruct related as[[_[k ownMajor]]|[impossible _]];[|lia].
      pose proof(proj1(proj2(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c k cb ownMajor)))as targetEq.
      assert(memberEqual:m=k)by(exact(eq_trans(eq_sym coordinate)targetEq)).
      rewrite memberEqual in datumAt.
      rewrite sourceCv,arity;exact(proj1(SourceConstructedOwnExecution.checked C M H env old mode fuel decl raw q out result
        nested block recs g pre gens facts c k j d cb ownMajor datumAt)).
    - exact(proj2(SourceConstructedOutsideEntries.checked C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts trees c b execution cb positive related)
        j cv(length ds)nf ctorBound entry). }
  assert(inClass:In(nestCtorNf ctx prog depth us ds cv fields res)(majorNfs(SourceTargetClasses.major recs c))).
  { destruct provenance as[[zero[levels[params[d[datumAt[sourceCv arity]]]]]]|[positive[levels[params[stack entry]]]]].
    - subst b;rewrite depthEq,(empty eq_refl),levels,params in inTable|-*;cbn[length]in inTable|-*.
      destruct related as[[_[k ownMajor]]|[impossible _]];[|lia].
      destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c k cb ownMajor)
        as[kbound[targetEq metadata]].
      destruct(metadata k ownMajor)as[named[lps[args[np[indices[constructors openers]]]]]].
      apply(SourceOwnClassRecords.checked _ _ _ _ _ _ passed context _ _ _
        (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)_ k inClasses ownMajor cv nf fields res).
      + rewrite <-constructors;exact(nth_error_In _ _ selected).
      + exact inTable.
    - destruct related as[[zero _]|[_[bounded[run matched]]]];[lia|].
      rewrite levels,params,stack in inTable|-*.
      exact(SourceNodeClassRecords.selected _ _ _ _ _ _ _ _ _
        (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)_ inClasses _ run matched
        _ depth cv nf fields res(nth_error_In _ _ selected)inTable). }
  pose proof(SourceConstructedTrueValuation.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution b bound)as valuation.
  assert(stackEq:prog=match b with 0=>[]|_=>rev(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns b))++SourcePosTree.ancestor(SourceNodeOwners.entry ns b)end).
  { destruct provenance as[[zero rest]|[positive[levels[params[stack entry]]]]].
    - subst b;exact(empty eq_refl).
    - rewrite levels,params in stack;destruct b;[lia|exact stack]. }
  change(SourceNodeAdmissible.Val C M H(em_cval middle)envC ctx own allBlocks ns phi base xs root
    (SourceDirectCallee.walkOwner ns par b)(fun _ _ _ _=>True)
    (match b with 0=>[]|_=>rev(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns b))++SourcePosTree.ancestor(SourceNodeOwners.entry ns b)end)
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs
      (match b with 0=>[]|_=>rev(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns b))++SourcePosTree.ancestor(SourceNodeOwners.entry ns b)end)))in valuation.
  rewrite <-stackEq in valuation.
  pose proof(proj1(SourceContextValuation.valuation C M H(em_cval middle)envC ctx(Env_find envC)phi base xs own allBlocks ns root
    (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))
    (SourceDirectCallee.walkOwner ns par b)(fun _ _ _ _=>True)prog
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs prog))valuation)as currentValuation.
  exists prog,cv,nf,us,ds,crest,kinds,fields,res,visits,depth.
  exact(conj depthEq(conj selected(conj walk(conj inClass(conj direct(conj inForest(conj empty(conj closed(conj progressive(conj crestAt(conj fieldFit currentValuation))))))))))).
Qed.
End Constructed.
End SourceConstructedTrueCallerClass.
Print Assumptions SourceConstructedTrueCallerClass.checked.
