(** One executed pass forest simultaneously contains every retained own
    constructor visit and covers every returned recursor class. Shared
    node numbering is therefore fixed before the call-landing proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  CachedBlockStatic SourceNestedPass NestedPassDerivation NestedPosDeriv NestedPosRecords NestedRootData NestedRootVisits
  NestedVisitOrder SourcePosTree SourceNodeOwners SourceReturnedClassRows SourceReturnedClassCoverage SourceClassSeedCoverage
  SourceRecursorWitness SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePassVisitForest.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall NestedPositivity.
Definition Execution ops q ctx holes trees:Prop:=exists roots seeds,
  trees=concat roots++concat seeds /\
  Forall2(fun cs visits=>PosD ops(passEnv q)ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))
    (ctxParams ctx)(ctxNames ctx)holes cs)visits)(passCtors q)roots /\
  Forall2(fun key visits=>PosD ops(passEnv q)ctx(seed(fst key))visits)
    (classSeeds ctx holes(passClasses q))seeds.
Theorem source:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  NoDup(InductiveBlocks.memberNames raw)->checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->
  exists ctx holes trees,
    blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes) /\
    NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees /\
    Execution(CoreKnot.opsAt mode fuel)q ctx holes trees /\
    (forall data,Forall2(Forall2(NestedRootData.Matches(CoreKnot.opsAt mode fuel)(passEnv q)ctx holes))(passCtors q)data->
      forall m d,In d(nth m data[])->exists visits,
      PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx
        (tele[](hiAt ctx 0)(NestedRootData.arity d)0(NestedRootData.crest d)
          (NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
      NestedVisitOrder.Included visits trees) /\
    forall envC nested block out g pre gens,
    SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
      (passReading q)(passClasses q)(passFormers q)block out g pre gens->
    forall c,c<length out->exists b,
      SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
        (map cv_type(passFormers q))ctx out(SourcePosTree.forest trees)c b.
Proof.
  intros mode fuel env raw rec q static unique passed.
  destruct(SourceNestedPass.pass mode fuel env raw rec q static unique passed)
    as[ctx[holes[roots[seeds[st[context[table[cache[records[rootRuns[seedRuns nodes]]]]]]]]]]].
  exists ctx,holes,(concat roots++concat seeds);split;[exact context|split].
  - rewrite <-table;exact(proj2 nodes).
  - split;[exists roots,seeds;exact(conj eq_refl(conj rootRuns seedRuns))|split].
    + intros data matching m d inside.
      destruct(NestedRootVisits.selected _ _ _ _ _ _ _ matching rootRuns m d inside)as[visits[walk included]].
      exists visits;split;[exact walk|intros t member;apply NestedVisitOrder.left;exact(included t member)].
    + intros envC nested block out g pre gens facts c bound.
      destruct(majorMember(SourceTargetClasses.major out c))as[m|]eqn:own.
      * exists 0;left;split;[reflexivity|exists m;exact own].
      * destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)facts c bound)
          as[target[targetBound[reading[major[inside member]]]]].
        destruct(SourceClassSeedCoverage.pass(CoreKnot.opsAt mode fuel)env raw rec q ctx holes(concat roots)seeds
          passed context seedRuns envC _ _
          (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
          (SourceTargetClasses.major out c)inside own)
          as[t[reached[run[matched rest]]]].
        apply In_nth_error in reached as[i selected].
        assert(size:i<length(SourcePosTree.forest(concat roots++concat seeds)))by(apply nth_error_Some;rewrite selected;discriminate).
        assert(entry:SourceNodeOwners.entry(SourcePosTree.forest(concat roots++concat seeds))(S i)=t).
        { unfold SourceNodeOwners.entry;replace(S i-1)with i by lia;exact(nth_error_nth _ _ SourcePosTree.defaultTree selected). }
        exists(S i);right;split;[lia|split;[lia|rewrite entry;exact(conj run matched)]].
Qed.
End SourcePassVisitForest.
Print Assumptions SourcePassVisitForest.source.
