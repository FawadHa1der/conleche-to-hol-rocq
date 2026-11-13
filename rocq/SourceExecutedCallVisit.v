(** An edge of the actual generated call relation selects a retained
    positivity leaf. Constructor checking and RHS generation are derived
    from the returned recursor row; erased entry agreement transfers the
    actual call arguments and index values to this particular visit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel UnionRec
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot CachedBlockStatic
  OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc HoleMono CtorReturn FieldInvariants NestedPosDeriv NestedPosShape NestedFieldLeaf
  SourcePosTree SourceFrame SourceClaims SourceFramedReading SourceNestedReading SourceNestedFieldPrefix SourceFieldRootVisits
  StoredLfpDatum SourceNodeAdmissible SourceModelExtension SourceFieldCallCore SourceCallLeafReading
  SourceRecursorWitness SourceReturnedClassCoverage SourceTargetClasses SourceReturnedConstructorExecution
  GeneratedCallData GeneratedCallExecution SourceGeneratedRetainedVisitReading
  RestoredTelescopeSyntax RestoredRecursivePath CallLeafReadback CallErasedReading SourceRetainedCallCandidate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExecutedCallVisit.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall OpenSyntaxFacts OpenTyping FlatPositivityMono NestedPositivity.
Section Visit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(fuel:nat)(env:Env)(raw:InductiveBlocks.BlockShape)(rec:bool)(q:BlockPass).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable oldmodel:EnvModel(passEnv q).
Variable envC:Env.
Variable model:EnvModel envC.
Hypothesis growth:SourceModelExtension.Holds(passEnv q)(em_cval oldmodel)envC(em_cval model).
Hypothesis static:CachedBlockStatic.Holds env.
Hypothesis passed:checkBlockPass ops env raw rec=ret q.
Variables(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(ns:list PosTree)
  (phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr)(tup:nat->list V->V).
Hypothesis normal:forall d e nf,opWhnf ops(passEnv q)d e=ret nf->SourceClaims.Red(passEnv q)oldmodel phi d e nf.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem checked:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H(em_cval model)envC ctx own blocks ns phi base xs root owner G prog sigma->
  forall nested block out g prefix gens,
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g prefix gens->
  forall c j decl nf us ds crest kinds nds cur visits,c<length out->
  nth_error(majorCtors(SourceTargetClasses.major out c))j=Some(decl,nf)->
  PosD ops(passEnv q)ctx(tele prog(hiAt ctx(length prog))nf 0 crest kinds nds cur)visits->
  In(nestCtorNf ctx prog(hiAt ctx(length prog))us ds decl nds cur)(majorNfs(SourceTargetClasses.major out c))->
  InductiveBlocks.memberNames(passShape q)=ctxNames ctx->
  SourceFramedReading.At(passEnv q)oldmodel phi sigma(hiAt ctx(length prog))crest->
  forall fs,HoleMonotonicity.SpineFit(em_cval model)envC phi sigma
    (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))nds)fs->
  length xs=length(genPrefix g)->ctxNumParams ctx<=length(genPrefix g)->
  forall c' point value,GeneratedCallData.Calls C M H(em_cval model)envC phi tup base
    (GeneratedCallData.data g(passReading q))xs c j fs(UnionRecursion.tagged C M c' point value)->
  exists fvs i target field ds' leaf vs indices sub n us' pre args,
    length fvs=nf /\i<nf /\c'<length out /\
    nth_error(readClasses(passReading q))c'=Some target /\
    SourceTargetClasses.major out c'=nth target(genClasses g)defaultMajor /\
    ihParts g target(length ds')field(length(genPrefix g)+length fvs)=Some(vs,indices) /\
    NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)(nth i nds defaultExpr)ds' leaf /\
    (NestedFieldLeaf.Leaf ctx prog leaf sub /\SourceNestedFieldPrefix.Included sub visits /\SourceFieldRootVisits.Included sub visits) /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds')leaf /\
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\
    CallLeafReadback.Origin ctx prog leaf n us' pre /\n=majorInd(nth target(genClasses g)defaultMajor) /\
    (let image:=RestoredTelescopeSyntax.imagesAfter
      (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
      (hiAt ctx(length prog)+i)vs in
      indices=skipn(majorNumParams(nth target(genClasses g)defaultMajor))(pre++map(replaceFVars image)(getAppArgs leaf)) /\
      targetClassMatch ops envC(passShape q)(map cv_type(passFormers q))
        (majorOpeners(nth target(genClasses g)defaultMajor))(majorLevels(nth target(genClasses g)defaultMajor))
        (majorArgs(nth target(genClasses g)defaultMajor))us'
        (firstn(majorNumParams(nth target(genClasses g)defaultMajor))(pre++map(replaceFVars image)(getAppArgs leaf)))=ret true) /\
    vs=RestoredRecursivePath.restoredVars
      (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
      (hiAt ctx(length prog)+i)(length(genPrefix g)+length fvs)ds' /\
    HoleMonotonicity.SpineFit(em_cval model)envC phi(HoleMonotonicity.consList(xs++fs)base)
      (FlatTelescopeAccessibility.readFields(length(genPrefix g)+length fvs)(map fvarTypeD vs))args /\
    point=tup c'(SourceCallLeafReading.ruleValues C M H envC model phi base xs(length(genPrefix g))fvs fs args indices) /\
    value=SpineModel.apps(nth i fs(P.pt C M))args /\
    SourceFieldCallCore.Result C M H envC model ctx phi base xs prog i(length(genPrefix g))fvs fs sigma leaf(map fvarTypeD vs) /\
    forall owner' G' sigma' fs',
    SourceNodeAdmissible.Val C M H(em_cval model)envC ctx own blocks ns phi base xs root owner' G' prog sigma'->
    SourceFramedReading.At(passEnv q)oldmodel phi sigma'(hiAt ctx(length prog))crest->
    HoleMonotonicity.SpineFit(em_cval model)envC phi sigma'
      (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))nds)fs'->
    SourceFieldCallCore.Result C M H envC model ctx phi base xs prog i(length(genPrefix g))fvs fs' sigma' leaf(map fvarTypeD vs).
Proof.
  intros owner G prog sigma admitted nested block out g prefix gens facts c j decl nf us ds crest kinds nds cur visits
    bound selected walk recorded names typed fs fit prefixSize np c' point value called.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts
    c j decl nf bound selected)as[targetBound[callerMajor[ctorAt[ctorRun[ctorValue[ctorCount[rhs[rhsAt generated]]]]]]]].
  pose proof(NestedPosShape.telescope ops(passEnv q)ctx
    (fun d e w run frame=>SourceNestedReading.normal_frame(passEnv q)oldmodel phi ops normal d e w run frame)_ _ walk)as output.
  cbn[NestedPosShape.TelescopeOutput]in output;rewrite Nat.add_0_r in output.
  destruct(output(SourceNestedReading.at_frame(passEnv q)oldmodel phi _ _ _ typed))as[scopes[resultScope[kindCount fieldCount]]].
  assert(fieldSize:length fs=ctorNumFields(GeneratedCallData.constructor g(passReading q)c j)).
  { pose proof(ConstructorReturnReading.spineFit_length V ST(em_cval model)envC phi _ _ _ fit)as size.
    rewrite ConstructorFieldInvariants.readFields_length,fieldCount in size;rewrite ctorCount;exact size. }
  destruct(GeneratedCallExecution.checked C M H(em_cval model)envC phi tup base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    classes facts _ c j rhs generated xs fs c' point value prefixSize fieldSize called)
    as[fvs[tail[fields[i[target[tele[actualVs[actualIndices[name[args[opened[restored[indexBound[kind[parts[callee[calleePos
      [calleeBound[calleeRow[calleeMajor[calleeName[calleeMember[argumentFit[pointEq valueEq]]]]]]]]]]]]]]]]]]]]]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ opened))as fvarCount.
  assert(actualArgumentCount:length args=length actualVs).
  { pose proof(ConstructorReturnReading.spineFit_length V ST(em_cval model)envC phi _ _ _ argumentFit)as count.
    rewrite ConstructorFieldInvariants.readFields_length,length_map in count;exact count. }
  rewrite callerMajor in recorded.
  assert(partsAt:ihParts g target tele(nth i fields defaultExpr)(length(genPrefix g)+length fvs)=Some(actualVs,actualIndices)).
  { rewrite fvarCount;exact parts. }
  destruct(SourceGeneratedRetainedVisitReading.checked C M H mode fuel env raw rec q oldmodel envC model growth static passed
    (map cv_type(passFormers q))(genClasses g)(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    ctx own blocks ns phi base xs root normal frames parameters owner G prog sigma admitted
    (passReading q)(GeneratedCallData.classOf(passReading q)c)decl nf(GeneratedCallData.constructor g(passReading q)c j)
    us ds crest kinds nds cur visits ctorRun walk recorded names typed fs fit i target tele kind ltac:(rewrite <-ctorCount;exact indexBound)
    (length(genPrefix g))fvs tail fields g actualVs actualIndices opened restored eq_refl partsAt prefixSize np)
    as[field[ds'[leaf[vs[indices[sub[n[us'[pre[readParts[path[leafVisits[leafFrame[occurs[origin[named[indexShape[vsCount
      [vars[domainEq[indexEq[reading canonical]]]]]]]]]]]]]]]]]]]]]].
  assert(teleCount:tele=length ds').
  { assert(count:length actualVs=tele).
    { unfold ihParts in partsAt.
      destruct(openPisAtFvars tele(nth i fields defaultExpr)(length(genPrefix g)+length fvs))as[[openedVars body]|]eqn:opening;try discriminate.
      inversion partsAt;subst actualVs;exact(proj1(openPisAtFvars_vars _ _ _ _ _ opening)). }
    rewrite count in vsCount;exact vsCount. }
  assert(canonicalFit:HoleMonotonicity.SpineFit(em_cval model)envC phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(length(genPrefix g)+length fvs)(map fvarTypeD vs))args).
  { rewrite <-(CallErasedReading.fields _ _ domainEq _),fvarCount;exact argumentFit. }
  assert(canonicalPoint:point=tup c'(SourceCallLeafReading.ruleValues C M H envC model phi base xs(length(genPrefix g))fvs fs args indices)).
  { rewrite <-(CallErasedReading.indices C M H envC model phi base xs _ fvs fs args _ _ indexEq).
    unfold SourceCallLeafReading.ruleValues;rewrite fvarCount,actualArgumentCount;exact pointEq. }
  assert(uniform:forall owner' G' sigma' fs',
    SourceNodeAdmissible.Val C M H(em_cval model)envC ctx own blocks ns phi base xs root owner' G' prog sigma'->
    SourceFramedReading.At(passEnv q)oldmodel phi sigma'(hiAt ctx(length prog))crest->
    HoleMonotonicity.SpineFit(em_cval model)envC phi sigma'
      (FlatTelescopeAccessibility.readFields(hiAt ctx(length prog))nds)fs'->
    SourceFieldCallCore.Result C M H envC model ctx phi base xs prog i(length(genPrefix g))fvs fs' sigma' leaf(map fvarTypeD vs)).
  { intros owner' G' sigma' fs' accepted typed' fit';rewrite vars.
    exact(SourceRetainedCallCandidate.checked C M H(passEnv q)oldmodel envC model ops ctx own blocks ns
      phi base xs root growth normal frames parameters prog nf crest kinds nds cur visits walk
      i(nth i nds defaultExpr)ds' leaf ltac:(apply nth_error_nth';rewrite fieldCount,<-ctorCount;exact indexBound)
      path leafFrame(ctorDeclared(GeneratedCallData.constructor g(passReading q)c j))
      (length(genPrefix g))fvs tail ltac:(rewrite <-ctorCount;exact opened)prefixSize np
      owner' G' sigma' fs' accepted typed' fit'). }
  exists fvs,i,target,field,ds',leaf,vs,indices,sub,n,us',pre,args.
  split;[rewrite fvarCount;exact ctorCount|split;[rewrite <-ctorCount;exact indexBound|split;[exact calleeBound|]]].
  split;[exact calleeRow|split;[exact calleeMajor|split;[rewrite <-teleCount;exact readParts|]]].
  exact(conj path(conj leafVisits(conj leafFrame(conj occurs(conj origin(conj named(conj indexShape
    (conj vars(conj canonicalFit(conj canonicalPoint(conj valueEq(conj reading uniform)))))))))))).
Qed.
End Visit.
End SourceExecutedCallVisit.
Print Assumptions SourceExecutedCallVisit.checked.
