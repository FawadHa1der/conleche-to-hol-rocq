(** The accepted pass and actual generated recursor stage cover every
    returned recursor class by node zero or a real reached outside node.
    Recursor and class positions remain separate throughout extraction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  CachedBlockStatic SourceRecursorWitness SourceTargetClasses SourceReturnedClassRows SourceClassSeedCoverage
  NestedPosDeriv NestedPosRecords SourcePosTree SourceNodeRuns SourceNodeMatch SourceNodeOwners.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedClassCoverage.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Definition Related ops envI envC p tys ctx out ns c b:=
  (b=0 /\exists m,majorMember(SourceTargetClasses.major out c)=Some m) \/
  (0<b /\b<=length ns /\SourceNodeRuns.Runs ops envI ctx(SourceNodeOwners.entry ns b) /\
    SourceNodeMatch.Matches ops envC p tys ctx(SourceTargetClasses.major out c)(SourceNodeOwners.entry ns b)).
Lemma class_run:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->
  checkBlockClasses ops(passEnv q)(passShape q)(passParams q)(passCtors q)=ret(passReading q,passClasses q).
Proof.
  intros ops env raw rec q run;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]];apply bind_ok in run as[[css sorts][ctors run]];
    apply bind_ok in run as[[ctx holes][context run]];apply bind_ok in run as[[rd majors][classes run]];
    apply bind_ok in run as[[ks[nfs mid]][positive run]];apply bind_ok in run as[final[seeds run]];
    inversion run;subst q;exact classes.
Qed.
Theorem source:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  NoDup(InductiveBlocks.memberNames raw)->checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->
  exists ctx holes trees,
    blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes) /\
    NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees /\
    forall envC nested block out g pre gens,
    SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
      (passReading q)(passClasses q)(passFormers q)block out g pre gens->
    forall c,c<length out->exists b,
      Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)(map cv_type(passFormers q))ctx out
        (SourcePosTree.forest trees)c b.
Proof.
  intros mode fuel env raw rec q static unique passed.
  destruct(SourceClassSeedCoverage.source mode fuel env raw rec q static unique passed)
    as[ctx[holes[trees[context[records coverage]]]]].
  exists ctx,holes,trees;split;[exact context|split;[exact records|]].
  intros envC nested block out g pre gens facts c bound.
  destruct(majorMember(SourceTargetClasses.major out c))as[m|]eqn:own.
  - exists 0;left;split;[reflexivity|exists m;exact own].
  - pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as normals.
    destruct(SourceReturnedClassRows.checked(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)(passParams q)
      (passCtors q)(passReading q)(passClasses q)nested(passTable q)(passFormers q)block out g pre gens
      (class_run _ _ _ _ _ passed)facts c bound)as[target[tc[rc[major[inside member]]]]].
    destruct(coverage envC(map cv_type(passFormers q))(genClasses g)normals(SourceTargetClasses.major out c)inside own)
      as[t[reached[run[matched rest]]]].
    apply In_nth_error in reached as[i selected].
    assert(size:i<length(SourcePosTree.forest trees))by(apply nth_error_Some;rewrite selected;discriminate).
    assert(entry:SourceNodeOwners.entry(SourcePosTree.forest trees)(S i)=t).
    { unfold SourceNodeOwners.entry;replace(S i-1)with i by lia;exact(nth_error_nth _ _ SourcePosTree.defaultTree selected). }
    exists(S i);right;split;[lia|split;[lia|rewrite entry;exact(conj run matched)]].
Qed.
End SourceReturnedClassCoverage.
Print Assumptions SourceReturnedClassCoverage.source.
