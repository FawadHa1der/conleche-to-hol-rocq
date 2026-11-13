(** Actual generated RHS closure, prefix scope and name support are
    extracted at the selected returned constructor position. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceInstalledInvariant
  SourcePassGeneratorClosure SourcePassContextParameters SourceReturnedBoundedPrefix SourceReturnedClassRows
  SourceReturnedClassCoverage SourceRecursorWitness SourceTargetClasses GeneratedPrefixClosed ClassOpenerCount
  CachedBlockStatic FlatTeleAcc SourceConstructedGenerator SourceReturnedConstructorExecution
  BlockRecCheck BlockRecursorFacts RecursorBatchFacts GeneratedRuleDomains GeneratedRecursorLevels StoredRuleScopes
  GeneratedCallData U4Slots ResolvedBlockValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRuleInputs.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation installed:=(SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior))).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Theorem checked:forall c j cv nf,c<length recs->
  nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)->
  exists rhs,
  nth_error(snd(snd(nth c recs SourceTargetClasses.defaultRow)))j=Some rhs /\
  classGenRule g(classRecOf(readClasses(passReading q))gens)(map LParam(GeneratedRecursorLevels.params(passShape q)))
    (GeneratedCallData.classOf(passReading q)c)(GeneratedCallData.constructor g(passReading q)c j)=Some rhs /\
  hasFvar rhs=false /\ConstructorU4Slots.FieldsScoped 0(genPrefix g) /\
  ResolvedBlockValues.FieldsResolve envC(FlatTelescopeAccessibility.readFields 0(genPrefix g)).
Proof.
  intros c j cv nf cb selected.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c j cv nf cb selected)
    as(targetBound & majorAt & ctorAt & ctorRun & ctorValue & ctorCount & rhs & rhsAt & rule).
  destruct(nth c recs SourceTargetClasses.defaultRow)as[rcv[major rhss]]eqn:row.
  assert(rowAt:nth_error recs c=Some(rcv,(major,rhss)))by(rewrite <-row;apply nth_error_nth';exact cb).
  pose proof(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as types.
  pose proof(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as rules.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ types rules)as[_[_ aligned]].
  destruct(aligned c rcv major rhss rowAt)as[rc[incoming[target[recAt[targetAt[typeRun majorEq]]]]]].
  assert(targetEq:GeneratedCallData.classOf(passReading q)c=target).
  { unfold GeneratedCallData.classOf;exact(nth_error_nth _ _ 0 targetAt). }
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules c rcv major rhss rowAt)
    as[target'[cvAt[targetAt'[majorEq' ruleRun]]]].
  rewrite targetAt in targetAt';inversion targetAt';subst target'.
  destruct(BlockRecursorFacts.classRulesOk_indexed _ _ _ _ _ _ _ _ _ j _ ruleRun
    ltac:(rewrite <-targetEq;exact ctorAt))as[rhs'[rhsAt'[generated checkedRule]]].
  cbn[fst snd]in rhsAt,rule;rewrite rhsAt in rhsAt';inversion rhsAt';subst rhs'.
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)types rules c rcv major rhss rowAt)as[levels scope].
  exists rhs;split;[exact rhsAt|split;[rewrite <-levels;exact rule|split]].
  - exact(proj1(proj2 checkedRule)).
  - split.
    + rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
      exact(GeneratedPrefixClosed.checked_prefix_scope _ _ _ _ _ _ _ _ _
        (SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
        (SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
        (proj1(SourceConstructedGenerator.closed C M H env old prior mode fuel decl raw q out result
          nested block recs g pre gens facts))typeRun).
    + exact(GeneratedRuleDomains.checked_prefix _ _ _ _ _ _ _ _ typeRun).
Qed.
End Constructed.
End SourceConstructedRuleInputs.
Print Assumptions SourceConstructedRuleInputs.checked.
