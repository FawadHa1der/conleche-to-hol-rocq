(** The complete accepted block pass yields both the root constructor
    derivations and the outside seed derivations in its exact final normal-
    form table. All root, seed and cache inputs are recovered from executed
    checks. Only raw whnf frame preservation is supplied at this layer. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceFrame SourceScopes FormerCheckFacts BlockHoleFacts BlockCheckedFrames BlockParameterFrames NestRootFrames
  TemporarySyntaxScopes NestedPosDeriv NestedPosRecords NestedRootContext NestedRootDerivation NestedSeedDerivation ClassSeedInputs.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPassDerivation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall NestedPositivity.
Definition Evidence ops q:Prop:=exists ctx holes roots seeds st,
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes) /\
  stateCtorNfs st=passTable q /\NestedPosRecords.Cache ops(passEnv q)ctx st /\
  NestedRootDerivation.Records ops(passEnv q)ctx(passTable q)holes(passCtors q) /\
  Forall2(fun cs trees=>PosD ops(passEnv q)ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))
    (ctxParams ctx)(ctxNames ctx)holes cs)trees)(passCtors q)roots /\
  Forall2(fun seed trees=>PosD ops(passEnv q)ctx(NestedPositivity.seed(fst seed))trees)
    (classSeeds ctx holes(passClasses q))seeds /\
  NestedPosRecords.NodesIn ops(passEnv q)ctx emptyState st(concat roots++concat seeds).
Theorem pass:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->SourceScopes.Scoped env->
  NoDup(InductiveBlocks.memberNames raw)->
  (forall d e w,opWhnf ops(passEnv q)d e=ret w->SourceFrame.Frame d e->SourceFrame.Frame d w)->Evidence ops q.
Proof.
  intros ops env raw rec q executed old_scopes unique normal;unfold checkBlockPass in executed.
  apply bind_ok in executed as[[env1[cvs p]][formers executed]].
  apply bind_ok in executed as[[css sorts][constructors executed]].
  apply bind_ok in executed as[[ctx holes][context executed]].
  apply bind_ok in executed as[[rd ms][classes executed]].
  apply bind_ok in executed as[[kinds[nfs mid]][positivity executed]].
  apply bind_ok in executed as[final[seeds_run executed]];inversion executed;subst q;cbn[fst snd passEnv]in normal.
  pose proof(TemporarySyntaxScopes.scopes ops env env1 raw p rec cvs formers old_scopes)as scopes.
  pose proof(BlockCheckedFrames.formers _ _ _ _ _ _ _ formers)as former_scopes.
  destruct(NestRootFrames.context env1(Env_find env1)p cvs ctx holes scopes ltac:(reflexivity)former_scopes context)
    as[lookup[hole_count images]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[levels[params[param_count holes_run]]]].
  assert(ctx_unique:NoDup(ctxNames ctx)).
  { rewrite names;unfold InductiveBlocks.memberNames.
    rewrite(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ formers)));exact unique. }
  pose proof(NestedRootContext.checked ops env raw rec env1 cvs p ctx holes formers context ctx_unique)as root.
  unfold checkBlockPositivity in positivity;rewrite context in positivity;cbn[bind ret fst snd]in positivity.
  apply bind_ok in positivity as[[][uniform positivity]];apply bind_ok in positivity as[[normals st][walk positivity]].
  apply bind_ok in positivity as[[][sort_run positivity]];inversion positivity;subst kinds nfs mid.
  destruct(NestedRootDerivation.groups ops env1 ctx scopes lookup root normal css holes emptyState normals st walk
    hole_count(BlockCheckedFrames.constructors _ _ _ _ _ _ _ constructors)images(NestedPosRecords.cache_empty ops env1 ctx))
    as[cache[records[roots[root_derivs nodes]]]].
  destruct(BlockParameterFrames.parameters p cvs(Env_find env1)ctx holes former_scopes context)as[param_frames param_length].
  pose proof(ClassSeedInputs.checked ops env1 p(ctxParams ctx)css rd ms param_frames param_length classes)as major_inputs.
  pose proof(ClassSeedInputs.classes env1 p ctx holes lookup names params param_count hole_count holes_run images ms major_inputs)as seed_inputs.
  destruct(NestedSeedDerivation.seeds ops env1 ctx scopes lookup root normal(classSeeds ctx holes ms)st final seed_inputs seeds_run cache)
    as[final_cache[seeds[seed_derivs later]]].
  exists ctx,holes,roots,seeds,final;cbn[passShape passFormers passEnv passTable passCtors passClasses].
  split;[exact context|split;[reflexivity|split;[exact final_cache|split]]].
  - intros cs member;apply(NestedPosRecords.ctors_mono ops env1 ctx(stateCtorNfs st)(stateCtorNfs final));
      [|exact(records cs member)].
    intros entry belongs;destruct(proj1 later)as[added equal];rewrite equal;apply in_app_iff;left;exact belongs.
  - split;[exact root_derivs|split;[exact seed_derivs|]].
    exact(NestedPosRecords.nodes_trans ops env1 ctx emptyState st final(concat roots)(concat seeds)nodes later).
Qed.
End NestedPassDerivation.
Print Assumptions NestedPassDerivation.pass.
