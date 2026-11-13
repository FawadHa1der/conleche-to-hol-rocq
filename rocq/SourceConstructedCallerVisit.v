(** Every actual caller node has a fixed constructor visit before
    candidate quantification. Root and outside branches retain their
    exact source constructor provenance, direct roots and updated owner. *)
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
  SourceConstructedRootCandidate SourceConstructedOutsideCandidate SourceConstructedNodeAdmission SourceDirectCallee
  SourceExecutedNodeScopes SourceNodeScopes NestedRootData NestedVisitRoots NestedVisitOrder StoredConstructorReading SourceNodeCoordinates
  SourceExecutedCallVisit SourceModelExtension SourceClaims ConstructorFieldDomains CtorReturn FieldInvariants
  SourceConstructedCallFacts SourceCallDirectTarget SourceReturnedClassCoverage CallLeafReadback NestedFieldLeaf
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallerVisit.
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
  forall b,b<S(length ns)->forall m,m<StoredLfpDatum.width(datum b)->forall j,j<StoredLfpDatum.constructorCount(datum b)m->
  exists prog owner cv nf us ds crest kinds fields res visits depth,
    depth=hiAt ctx(length prog) /\
    NestedPositivity.PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx(NestedPositivity.tele prog depth nf 0 crest kinds fields res)visits /\
    In(nestCtorNf ctx prog depth us ds cv fields res)(passTable q) /\
    (forall t,In t visits->b=0 \/In t(SourcePosTree.children(SourceNodeOwners.entry ns b))) /\
    (forall t,In t visits->In t ns) /\
    (b=0->prog=[]) /\(0<b->forall i,owner i=SourceDirectCallee.walkOwner ns par b i) /\
    SourceNodeReadback.ClosedStack prog /\
    ((b=0 /\us=map LParam(ctxLps ctx) /\ds=ctxParams ctx /\exists d,nth_error(nth m(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)[])j=Some d /\
      cv=NestedRootData.source d /\nf=NestedRootData.arity d) \/
     (0<b /\us=keyLevels(SourcePosTree.key(SourceNodeOwners.entry ns b)) /\
       ds=keyArgs(SourcePosTree.key(SourceNodeOwners.entry ns b)) /\
       prog=rev(grpNews us ds(hiAt ctx(length(SourcePosTree.ancestor(SourceNodeOwners.entry ns b))))
         (SourcePosTree.group(SourceNodeOwners.entry ns b)))++SourcePosTree.ancestor(SourceNodeOwners.entry ns b) /\
       StoredConstructorReading.Entry C M H(datum b)(passEnv q)m j cv(length ds)nf)) /\
    forall G rho Y,
    SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks ns phi base xs root par b G rho->
    Tuples.InTupleSpace C M(StoredLfpDatum.level(datum b)(psi b))(StoredLfpDatum.width(datum b))
      (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y->
    forall idx fs,StoredLfpDatum.Fits C M H(datum b)(psi b)rho Y idx m j fs->
    exists sigma,SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root owner
      (NestedRecursion.addOwn C M G b(StoredLfpDatum.width(datum b))(StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y)prog sigma /\
    SourceFramedReading.SourceFramedReading.At(passEnv q)first phi sigma depth crest /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi sigma(FlatTelescopeAccessibility.readFields depth fields)fs.
Proof.
  intros phi base xs trees prefixFit execution recorded ns par datum psi frame b bound m member j ctorBound.
  destruct b as[|b].
  - destruct(SourceConstructedRootCandidate.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
      block recs g pre gens actual phi base xs trees prefixFit execution m member j ctorBound)
      as[d[visits[selected[checkD[walk[direct[included[inTable uniform]]]]]]]].
    exists [],(SourceNodeOwners.owner ns par 0),(NestedRootData.source d),(NestedRootData.arity d),
      (map LParam(ctxLps ctx)),(ctxParams ctx),(NestedRootData.crest d),(NestedRootData.kinds d),
      (NestedRootData.fields d),(NestedRootData.result d),visits,(hiAt ctx 0).
    split;[reflexivity|split;[exact walk|split;[exact inTable|split;[intros;left;reflexivity|split;[intros t it;apply SourcePosTree.root_in;exact(direct t it)|]]]]].
    split;[reflexivity|split;[intros impossible;lia|split;[constructor|split;[left;repeat split;try reflexivity;exists d;auto|]]]].
    intros G rho Y admitted typed idx fs fit.
    destruct(uniform G rho Y admitted typed idx fs fit)as[crestAt[fieldFit valuation]].
    exists(StoredLfpDatum.frame C M H own phi rho Y);exact(conj valuation(conj crestAt fieldFit)).
  - set(t:=SourceNodeOwners.entry ns(S b)).
    set(prog:=SourcePosTree.ancestor t).
    set(grp:=SourcePosTree.group t).
    set(us:=keyLevels(SourcePosTree.key t)).
    set(ds:=keyArgs(SourcePosTree.key t)).
    set(dep:=hiAt ctx(length prog)).
    set(d:=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t))).
    set(u:=UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))us).
    assert(datumEqual:datum(S b)=d)by(apply SourceNodeCoordinates.datum;lia).
    assert(levelEqual:psi(S b)=u)by(apply SourceNodeCoordinates.levels;lia).
    assert(stored:In d allBlocks).
    { apply SourceNodeList.selected_recorded;exact(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta). }
    pose proof(SourceSignedContext.widths C M H _ _ _ currentSigned d stored)as width.
    assert(members:m<StoredLfpDatum.members d)by(rewrite <-width,<-datumEqual;exact member).
    rewrite datumEqual in ctorBound.
    destruct(SourceConstructedOutsideCandidate.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
      block recs g pre gens actual phi base xs trees prefixFit execution recorded(S b)ltac:(lia)ltac:(fold ns;lia)m members j ctorBound)
      as[cv[nf[crest[kinds[fields[res[visits[entry[crestRun[walk[direct[included[inTable[fieldCount[kindCount uniform]]]]]]]]]]]]]]].
    set(news:=grpNews us ds dep grp).
    set(owner:=fun i=>if i<?length prog then SourceNodeOwners.owner ns par(S b)i else S b).
    exists(rev news++prog),owner,cv,nf,us,ds,crest,kinds,fields,res,visits,(dep+length grp).
    split.
    + unfold news,dep,grpNews;rewrite length_app,length_rev,length_map;unfold hiAt;lia.
    + split;[exact walk|split;[exact inTable|split;[intros k kin;right;exact(direct k kin)|split]]].
      * intros k kin;apply(SourcePosTree.forest_child trees t k).
        -- apply SourceNodeOwners.entry_in;fold ns;lia.
        -- exact(direct k kin).
      * split;[intros impossible;discriminate|split;[intros positive i;reflexivity|split]].
        -- apply SourceNodeScopes.group_stack.
           ++ pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t
                ltac:(apply SourceNodeOwners.entry_in;fold ns;lia))as running.
              destruct(proj1(proj2(proj2 running)))as[equal|equal];unfold prog;rewrite equal.
              ** exact(proj1(proj1(Forall_forall _ _)(SourceExecutedNodeScopes.checked _ _ _ _ _ execution)t
                   ltac:(apply SourceNodeOwners.entry_in;fold ns;lia))).
              ** constructor.
           ++ pose proof(proj2(proj1(Forall_forall _ _)(SourceExecutedNodeScopes.checked _ _ _ _ _ execution)t
                ltac:(apply SourceNodeOwners.entry_in;fold ns;lia)))as args.
              apply Forall_forall;intros e inside;exact(proj1(proj1(Forall_forall _ _)args e inside)).
        -- split;[right;split;[lia|split;[reflexivity|split;[reflexivity|split;[reflexivity|rewrite datumEqual;exact entry]]]]|].
           intros G rho Y admitted typed idx fs fit.
           pose proof(proj2(SourceConstructedNodeAdmission.checked C M H env old prior mode fuel sourceNp decl raw q out result
             shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
             block recs g pre gens actual phi base xs trees prefixFit execution(S b)bound G rho admitted))as indicesEqual.
           change(forall i,i<StoredLfpDatum.width(datum(S b))->
             StoredLfpDatum.indices C M H(datum(S b))(psi(S b))rho i=
             StoredLfpDatum.indices C M H(datum(S b))(psi(S b))(frame(S b))i)in indicesEqual.
           destruct admitted as[sigma[accepted equal]].
           assert(candidate:Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u rho)Y).
           { rewrite <-datumEqual,<-levelEqual;intros i inside;rewrite(indicesEqual i inside);exact(typed i inside). }
           rewrite datumEqual,levelEqual in fit.
           rewrite equal in candidate,fit.
           rewrite SourceNodeCoordinates.entry_successor in uniform.
           unfold d,u,us,t in candidate,fit;rewrite ?SourceNodeCoordinates.entry_successor in candidate,fit.
           destruct(uniform G sigma Y accepted candidate idx fs fit)as[crestAt[fieldFit valuation]].
           unfold owner,news,dep,prog,grp,us,ds,t;rewrite ?SourceNodeCoordinates.entry_successor.
           eexists;exact(conj valuation(conj crestAt fieldFit)).
Qed.
End Constructed.
End SourceConstructedCallerVisit.
Print Assumptions SourceConstructedCallerVisit.checked.
