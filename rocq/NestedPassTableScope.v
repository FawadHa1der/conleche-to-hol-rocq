(** Every entry of the exact accepted pass table is closed and uses
    only common parameter fvars. Both root construction and outside seeds
    are included; the input scope facts are recovered from actual checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  FlatPosMono SourceFrame SourceScopes SourceFramedReading FormerCheckFacts BlockHoleFacts BlockCheckedFrames
  BlockParameterFrames NestRootFrames TemporarySyntaxScopes ClassSeedInputs NestedTableFields NestedTableRoots.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPassTableScope.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall FlatPositivityMono.
Theorem pass:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->SourceScopes.Scoped env->
  (forall d e nf,opWhnf ops(passEnv q)d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf)->
  Forall(fun entry=>Scoped(InductiveBlocks.bs_nP(passShape q))(nfType entry))(passTable q).
Proof.
  intros ops env raw rec q executed oldScopes normal;unfold checkBlockPass in executed.
  apply bind_ok in executed as[[env1[cvs p]][formers executed]];
    apply bind_ok in executed as[[css sorts][constructors executed]];
    apply bind_ok in executed as[[ctx holes][context executed]];
    apply bind_ok in executed as[[rd ms][classes executed]];
    apply bind_ok in executed as[[kinds[nfs mid]][positivity executed]];
    apply bind_ok in executed as[final[seedRun executed]];inversion executed;subst q;cbn[fst snd passEnv]in normal.
  pose proof(TemporarySyntaxScopes.scopes ops env env1 raw p rec cvs formers oldScopes)as scopes.
  pose proof(BlockCheckedFrames.formers _ _ _ _ _ _ _ formers)as formerScopes.
  destruct(NestRootFrames.context env1(Env_find env1)p cvs ctx holes scopes ltac:(reflexivity)formerScopes context)
    as[lookup[holeCount images]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[levels[params[paramCount holesRun]]]].
  destruct(BlockParameterFrames.parameters p cvs(Env_find env1)ctx holes formerScopes context)as[paramFrames paramLength].
  assert(parameterScope:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)).
  { apply Forall_forall;intros e inside;rewrite params;exact(SourceFramedReading.scope _ _(proj1(Forall_forall _ _)paramFrames e inside)). }
  unfold checkBlockPositivity in positivity;rewrite context in positivity;cbn[bind ret fst snd]in positivity.
  apply bind_ok in positivity as[[][uniform positivity]];apply bind_ok in positivity as[[normals st][walk positivity]];
    apply bind_ok in positivity as[[][sortRun positivity]];inversion positivity;subst kinds nfs mid.
  pose proof(NestedTableRoots.groups ops env1 ctx scopes lookup parameterScope normal css holes emptyState normals st walk
    holeCount(BlockCheckedFrames.constructors _ _ _ _ _ _ _ constructors)images ltac:(constructor))as rootTable.
  pose proof(ClassSeedInputs.checked ops env1 p(ctxParams ctx)css rd ms paramFrames paramLength classes)as majorInputs.
  pose proof(ClassSeedInputs.classes env1 p ctx holes lookup names params paramCount holeCount holesRun images ms majorInputs)as seedInputs.
  pose proof(NestedTableRoots.seeds ops env1 ctx scopes lookup parameterScope normal _ st final seedInputs seedRun rootTable)as finalTable.
  cbn[passShape passTable];rewrite <-params;exact finalTable.
Qed.
Theorem range:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->SourceScopes.Scoped env->
  (forall d e nf,opWhnf ops(passEnv q)d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf)->
  forall entry,In entry(passTable q)->fvarRange(nfType entry)<=InductiveBlocks.bs_nP(passShape q)+InductiveBlocks.blockK(passShape q).
Proof.
  intros ops env raw rec q accepted scopes normal entry inside.
  destruct(proj1(Forall_forall _ _)(pass ops env raw rec q accepted scopes normal)entry inside);lia.
Qed.
End NestedPassTableScope.
Print Assumptions NestedPassTableScope.pass.
