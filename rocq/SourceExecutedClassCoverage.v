(** Every bounded returned class is covered by the same executed forest.
    Seed coverage is recovered from that execution rather than supplied
    as a separate semantic condition or a separately chosen forest. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourcePassVisitForest SourceReturnedClassCoverage SourceReturnedClassRows SourceClassSeedCoverage
  SourceTargetClasses SourceRecursorWitness SourcePosTree SourceNodeOwners.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExecutedClassCoverage.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Theorem checked:forall ops env raw rec q ctx holes trees,
  checkBlockPass ops env raw rec=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  SourcePassVisitForest.Execution ops q ctx holes trees->
  forall envC nested block out g pre gens,
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c,c<length out->exists b,
    SourceReturnedClassCoverage.Related ops(passEnv q)envC(passShape q)(map cv_type(passFormers q))
      ctx out(SourcePosTree.forest trees)c b.
Proof.
  intros ops env raw rec q ctx holes trees passed context[roots[seeds[-> [rootRuns seedRuns]]]]
    envC nested block out g pre gens facts c cb.
  destruct(majorMember(SourceTargetClasses.major out c))as[m|]eqn:own.
  - exists 0;left;split;[reflexivity|exists m;exact own].
  - destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)facts c cb)
      as[target[targetBound[reading[major[inside member]]]]].
    destruct(SourceClassSeedCoverage.pass ops env raw rec q ctx holes(concat roots)seeds passed context seedRuns
      envC _ _ (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
      (SourceTargetClasses.major out c)inside own)as[t[reached[run[matched rest]]]].
    apply In_nth_error in reached as[i selected].
    assert(size:i<length(SourcePosTree.forest(concat roots++concat seeds)))by(apply nth_error_Some;rewrite selected;discriminate).
    assert(entry:SourceNodeOwners.entry(SourcePosTree.forest(concat roots++concat seeds))(S i)=t).
    { unfold SourceNodeOwners.entry;replace(S i-1)with i by lia;exact(nth_error_nth _ _ SourcePosTree.defaultTree selected). }
    exists(S i);right;split;[lia|split;[lia|rewrite entry;exact(conj run matched)]].
Qed.
End SourceExecutedClassCoverage.
Print Assumptions SourceExecutedClassCoverage.checked.
