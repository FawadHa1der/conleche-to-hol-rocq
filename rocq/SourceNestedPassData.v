(** Actual accepted block passes supply ordered constructor data, exact
    normalized output alignment, the final normal-form records and the
    executed absolute field-sort checks. The full nested syntax evidence
    is obtained from the source knot's proved structural preservation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockTail CoreKnot
  SourceFrame SourceScopes SourceShiftCalls SourceKnotShift CachedBlockStatic FormerCheckFacts BlockHoleFacts
  BlockCheckedFrames NestRootFrames TemporarySyntaxScopes NestedPosDeriv NestedRunDerivation NestedPosRecords
  NestedFieldDerivation NestedConstructorOutputs NestedRootContext NestedRootOutputs NestedRootData NestedPassData SourceNestedPass.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedPassData.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Theorem pass:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->NoDup(InductiveBlocks.memberNames raw)->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->
  exists ctx holes data outputs,
    blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)/\
    Forall2(Forall2(NestedRootData.Matches(CoreKnot.opsAt mode fuel)(passEnv q)ctx holes))(passCtors q)data/\
    Forall(Forall(fun d=>In(NestedRootData.record ctx d)(passTable q)))data/\
    outputs=map(map(NestedConstructorOutputs.output ctx))data/\
    passKinds q=map(map fst)outputs/\passNormals q=map(map snd)outputs/\
    checkAbsCtorSortsAll(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passCtors q)outputs=ret tt.
Proof.
  intros mode fuel env raw rec q static unique run.
  destruct(NestedPassData.extract(CoreKnot.opsAt mode fuel)q(SourceNestedPass.pass mode fuel env raw rec q static unique run))
    as[ctx[holes[data[context[matching recorded]]]]].
  pose proof run as executed;unfold checkBlockPass in executed.
  apply bind_ok in executed as[[env1[cvs p]][formers executed]].
  apply bind_ok in executed as[[css sorts][constructors executed]].
  apply bind_ok in executed as[[ctx' holes'][context' executed]].
  apply bind_ok in executed as[[reading classes][classrun executed]].
  apply bind_ok in executed as[[kinds[normals mid]][positivity executed]].
  apply bind_ok in executed as[final[seeds executed]];inversion executed;subst q.
  cbn[passShape passFormers passEnv]in context;rewrite context' in context;inversion context;subst ctx' holes'.
  cbn[passCtors passEnv]in matching.
  unfold checkBlockPositivity in positivity;rewrite context' in positivity;cbn[bind ret fst snd]in positivity.
  apply bind_ok in positivity as[[][uniform positivity]];apply bind_ok in positivity as[[outputs st][walk positivity]].
  apply bind_ok in positivity as[[][absolute positivity]];inversion positivity;subst kinds normals mid.
  pose proof(CachedBlockStatic.formers _ _ _ _ _ _ _ static formers)as next_static.
  pose proof(CachedBlockStatic.scopes _ next_static)as scopes.
  pose proof(BlockCheckedFrames.formers _ _ _ _ _ _ _ formers)as former_frames.
  destruct(NestRootFrames.context env1(Env_find env1)p cvs ctx holes scopes(fun _=>eq_refl)former_frames context')
    as[lookup[hole_count images]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context')as[names rest].
  assert(ctx_unique:NoDup(ctxNames ctx)).
  { rewrite names;unfold InductiveBlocks.memberNames.
    rewrite(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ formers)));exact unique. }
  pose proof(NestedRootContext.checked _ _ _ _ _ _ _ _ _ formers context' ctx_unique)as root.
  assert(derived:forall crest,NestedFieldDerivation.RunDeriv(CoreKnot.opsAt mode fuel)env1 ctx
    (nestPos(CoreKnot.opsAt mode fuel)env1 ctx(whnfWalkFuel crest))).
  { intro crest;apply NestedRunDerivation.run;[exact scopes|exact lookup|exact root|].
    intros d e out checked framed.
    exact(SourceShiftCalls.normal_frames env1(CoreKnot.pureKnot mode fuel)
      (SourceKnotShift.framed env1 scopes(CachedBlockStatic.rhs _ next_static)(CachedBlockStatic.projections _ next_static)fuel mode)
      d e out framed checked). }
  pose proof(NestedRootOutputs.groups(CoreKnot.opsAt mode fuel)env1 ctx holes derived hole_count images css data matching
    (BlockCheckedFrames.constructors _ _ _ _ _ _ _ constructors)emptyState outputs st walk
    (NestedPosRecords.cache_empty(CoreKnot.opsAt mode fuel)env1 ctx))as equal.
  exists ctx,holes,data,outputs;split;[exact context'|split;[exact matching|split;[exact recorded|]]].
  split;[exact equal|split;[reflexivity|split;[reflexivity|exact absolute]]].
Qed.
End SourceNestedPassData.
Print Assumptions SourceNestedPassData.pass.
