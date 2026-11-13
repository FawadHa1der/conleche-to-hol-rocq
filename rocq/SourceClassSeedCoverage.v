(** Executed block and class checks discharge the seed coverage inputs:
    common parameter identities, class argument scope, opener identity,
    and all actual seed traversals. The resulting node is in the same
    root-and-seed forest whose records populate the final pass table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  OpenSyntaxFacts SourceFrame BlockHoleFacts BlockParameterFrames BlockCheckedFrames
  ClassSeedInputs ClassOpenerCount NestedPosDeriv NestedPosRecords NestedPassDerivation SourceNestedPass
  SourcePosTree SourceNodeRuns SourceNodeMatch ClassSeedCoverage CachedBlockStatic CoreKnot.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClassSeedCoverage.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall NestedPositivity.
Theorem parameter_variables:forall p cvs find ctx holes,
  blockNestCtx p cvs find=ret(ctx,holes)->forall i,i<ctxNumParams ctx->
  exists ty,nth_error(ctxParams ctx)i=Some(EFVar i ty).
Proof.
  intros p cvs find ctx holes run;unfold blockNestCtx in run.
  apply bind_ok in run as[cv[first run]];apply bind_ok in run as[[ps tail][opened run]];
    apply bind_ok in run as[hs[holeRun run]];apply unwrap_ok in opened;inversion run;subst ctx holes.
  cbn[ctxNumParams ctxParams fst snd];destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[count vars].
  intros i bound;destruct(nth_error ps i)as[x|]eqn:selected.
  - destruct(vars i x selected)as[ty equal];cbn[Nat.add]in equal;subst x;exists ty;reflexivity.
  - apply nth_error_None in selected;lia.
Qed.
Theorem pass:forall ops env raw rec q ctx holes roots forests,
  checkBlockPass ops env raw rec=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  Forall2(fun seed trees=>PosD ops(passEnv q)ctx(NestedPositivity.seed(fst seed))trees)
    (classSeeds ctx holes(passClasses q))forests->
  forall envC tys ms,classesNfs ops envC(passShape q)tys(passTable q)(passClasses q)=ret ms->
  forall major,In major ms->majorMember major=None->
  exists t,In t(SourcePosTree.forest(roots++concat forests)) /\
    SourceNodeRuns.Runs ops(passEnv q)ctx t /\SourceNodeMatch.Matches ops envC(passShape q)tys ctx major t /\
    SourcePosTree.occurrence t=[] /\SourcePosTree.ancestor t=[].
Proof.
  intros ops env raw rec q ctx holes roots forests executed context seeds envC tys ms classRun major inside outside.
  unfold checkBlockPass in executed.
  apply bind_ok in executed as[[env1[cvs p]][formers executed]];
    apply bind_ok in executed as[[css sorts][constructors executed]];
    apply bind_ok in executed as[[ctx' holes'][context' executed]];
    apply bind_ok in executed as[[rd majors][classes executed]];
    apply bind_ok in executed as[[ks[nfs mid]][positivity executed]];
    apply bind_ok in executed as[final[seedRun executed]];inversion executed;subst q.
  cbn[passEnv passShape passFormers passClasses passTable]in context,seeds,classRun|-*.
  rewrite context' in context;inversion context;subst ctx' holes'.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context')as[names[levels[params[count holesRun]]]].
  destruct(BlockParameterFrames.parameters p cvs(Env_find env1)ctx holes
    (BlockCheckedFrames.formers _ _ _ _ _ _ _ formers)context')as[parameterFrames parameterCount].
  pose proof(ClassSeedInputs.checked ops env1 p(ctxParams ctx)css rd majors parameterFrames parameterCount classes)as majorFrames.
  pose proof(ClassOpenerCount.classes ops env1 p(ctxParams ctx)css rd majors classes)as openers.
  eapply(ClassSeedCoverage.checked ops env1 ctx holes majors forests holesRun count
    (parameter_variables _ _ _ _ _ context'));[|exact seeds|exact classRun|exact inside|exact outside].
  apply Forall_forall;intros m member;split;[exact(proj1(Forall_forall _ _)openers m member)|].
  destruct(proj1(Forall_forall _ _)majorFrames m member)as[frames other].
  apply Forall_forall;intros x contained;destruct(proj1(Forall_forall _ _)frames x contained)as[scoped[bounded leaves]].
  split;[exact bounded|rewrite params;exact(SourceFrame.wscoped_range _ _ scoped)].
Qed.
Theorem source:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  NoDup(InductiveBlocks.memberNames raw)->checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->
  exists ctx holes trees,
    blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes) /\
    NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees /\
    forall envC tys ms,classesNfs(CoreKnot.opsAt mode fuel)envC(passShape q)tys(passTable q)(passClasses q)=ret ms->
    forall major,In major ms->majorMember major=None->exists t,
      In t(SourcePosTree.forest trees) /\SourceNodeRuns.Runs(CoreKnot.opsAt mode fuel)(passEnv q)ctx t /\
      SourceNodeMatch.Matches(CoreKnot.opsAt mode fuel)envC(passShape q)tys ctx major t /\
      SourcePosTree.occurrence t=[] /\SourcePosTree.ancestor t=[].
Proof.
  intros mode fuel env raw rec q static unique run.
  destruct(SourceNestedPass.pass mode fuel env raw rec q static unique run)
    as[ctx[holes[roots[forests[st[context[table[cache[records[rootDerivs[seeds nodes]]]]]]]]]]].
  exists ctx,holes,(concat roots++concat forests);split;[exact context|split].
  - rewrite <-table;exact(proj2 nodes).
  - intros envC tys ms checked major inside outside.
    exact(pass(CoreKnot.opsAt mode fuel)env raw rec q ctx holes(concat roots)forests run context seeds
      envC tys ms checked major inside outside).
Qed.
End SourceClassSeedCoverage.
Print Assumptions SourceClassSeedCoverage.source.
