(** Every constructor position of a returned recursor uses the actual
    checked constructor and generated RHS at that same position. This
    applies equally to own and outside classes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts AcceptedRecursorStages AcceptedFormerDomains ClassCanonicalEntry
  SourceRecursorWitness SourceReturnedClassRows SourceTargetClasses GeneratedCallData.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedConstructorExecution.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env0 env p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  forall c j cv nf,c<length out->
  nth_error(majorCtors(SourceTargetClasses.major out c))j=Some(cv,nf)->
  let target:=GeneratedCallData.classOf rd c in
  let x:=GeneratedCallData.constructor g rd c j in
  target<length(genClasses g) /\SourceTargetClasses.major out c=nth target(genClasses g)defaultMajor /\
  nth_error(nth target(genCtors g)[])j=Some x /\
  classCtorOf ops env p(map cv_type cvs)rd(genClasses g)target(cv,nf)=ret x /\
  ctorVal x=cv /\ctorNumFields x=nf /\exists rhs,
  nth_error(snd(snd(nth c out SourceTargetClasses.defaultRow)))j=Some rhs /\
  classGenRule g(classRecOf(readClasses rd)gens)
    (map LParam(cv_lparams(fst(nth c out SourceTargetClasses.defaultRow))))target x=Some rhs.
Proof.
  intros ops env0 env p params ctors rd initial nested table cvs block out g pre gens
    classes facts c j cv nf bound selected target x.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[k[kbound[reading[major rest]]]].
  assert(targetEq:target=k)by(unfold target,GeneratedCallData.classOf;exact(nth_error_nth _ _ 0 reading)).
  destruct(proj2(AcceptedRecursorStages.classes_ctor_runs _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.constructors _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))k _
    (nth_error_nth'(genClasses g)defaultMajor kbound))as[row[rowAt rowRun]].
  cbn[Nat.add]in rowRun;rewrite <-major in rowRun.
  destruct(proj2(AcceptedFormerDomains.map_runs _ _ _ _ _ rowRun)j(cv,nf)selected)
    as[ctor[ctorAt ctorRun]].
  assert(exactCtor:x=ctor).
  { unfold x,GeneratedCallData.constructor;fold target;rewrite targetEq,(nth_error_nth _ _ [] rowAt).
    exact(nth_error_nth _ _ GeneratedCallData.defaultCtor ctorAt). }
  assert(exactAt:nth_error(nth target(genCtors g)[])j=Some x).
  { rewrite targetEq,exactCtor,(nth_error_nth _ _ [] rowAt);exact ctorAt. }
  destruct(nth c out SourceTargetClasses.defaultRow)as[recursor[actual rhss]]eqn:returned.
  assert(rowFound:nth_error out c=Some(recursor,(actual,rhss))).
  { rewrite <-returned;apply nth_error_nth';exact bound. }
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c recursor actual rhss rowFound)
    as[k'[recAt[reading'[major' rules]]]].
  rewrite reading in reading';inversion reading';subst k'.
  destruct(BlockRecursorFacts.classRulesOk_indexed _ _ _ _ _ _ _ _ _ j x rules
    ltac:(rewrite <-targetEq;exact exactAt))as[rhs[rhsAt[generated checkedRule]]].
  destruct(ClassCanonicalEntry.checked _ _ _ _ _ _ _ _ _ ctorRun)as[val[count canonical]].
  cbn[fst snd]in val,count.
  split;[rewrite targetEq;exact kbound|split;[rewrite targetEq;exact major|split;[exact exactAt|]]].
  split;[rewrite targetEq,exactCtor;exact ctorRun|split;[rewrite exactCtor;exact val|split]].
  - rewrite exactCtor;exact count.
  - exists rhs;split;[exact rhsAt|rewrite targetEq;exact generated].
Qed.
End SourceReturnedConstructorExecution.
Print Assumptions SourceReturnedConstructorExecution.checked.
