(** The complete actual cached general-block pass: former installation,
    constructor checks, classes, recursive positivity and outside seeds.
    Every stage supplies its own finite pure witness and query frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame SourceScopes SourceIndex
  CachedState CachedInvariant CachedExecutable CachedDeclarationChecks CachedBlockOps CachedBlockInstall
  CachedBlockPositivity CachedBlockRecCheck CachedBlockTail CachedBlockTailErasure CachedMappedErasure
  CachedBlockStatic CachedBlockQueries CachedConstructorGroups CachedBlockClassesSimulation
  CachedBlockPositivitySimulation CachedNestSeedsSimulation BlockCheckedFrames BlockParameterFrames ClassSeedFrames
  NestRootFrames NestLookupContext NestLookupBlock BlockHoleFacts BlockStageRefinement BlockClassRefinement BlockPositivityRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockPassSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockTail.
Module P:=UniformBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem pass:forall mode cachedFuel env s raw rec q out,CachedBlockStatic.Holds env->CSOK mode env s->
  K.checkBlockPass mode cachedFuel(SourceIndex.make env)raw rec s=ret(q,out)->
  exists fuel pure,q=CachedBlockTailErasure.index pure/\P.checkBlockPass(ops mode fuel)env raw rec=ret pure/\
    CachedBlockStatic.Holds(P.passEnv pure)/\CSOK mode(P.passEnv pure)out.
Proof.
  intros mode cachedFuel env s raw rec q out hstatic hs hr;unfold K.checkBlockPass in hr.
  apply bind_run in hr as[[fe1[cvs p]][post[hi hr]]].
  destruct(CachedBlockStatic.transition mode cachedFuel env s raw rec(fe1,(cvs,p))post hstatic hs hi)
    as[fi[env1[cvs'[p'[he[hinds[hstatic1 hs1]]]]]]].
  inversion he;subst fe1 cvs' p';clear he hi.
  apply bind_run in hr as[[][flushedState[hflush hr]]];inversion hflush;subst flushedState;clear hflush.
  cbn[fst snd]in hr.
  pose proof(BlockCheckedFrames.formers _ _ _ _ _ _ _ hinds)as hformers.
  pose proof(BlockCheckedFrames.members(B.bs_members p)cvs hformers)as hmembers.
  pose proof(CachedBlockStatic.related env1 hstatic1 mode cachedFuel)as calls.
  pose proof(CachedBlockStatic.scopes env1 hstatic1)as scopes.
  apply bind_run in hr as[[css sorts][postCtors[hcs hr]]].
  destruct(CachedConstructorGroups.block mode env1 env1 _ calls _ _ p css sorts postCtors hs1 hmembers hcs)
    as[hsCtors[fc hctors]].
  pose proof(BlockCheckedFrames.constructors _ _ _ _ _ _ _ hctors)as hconstructorFrames.
  apply bind_run in hr as[[ctxI holes][postCtx[hctx hr]]];apply lift_run in hctx as[hctx he];subst postCtx.
  rewrite(NestLookupBlock.context(SourceIndex.find(SourceIndex.make env1))(Env_find env1)(SourceIndex.make_find env1))in hctx.
  destruct(blockNestCtx p cvs(Env_find env1))as[err|[ctx hs0]]eqn:hctxPure;[discriminate|].
  inversion hctx;subst ctxI hs0;clear hctx;cbn[NestLookupBlock.mapContext fst snd NestLookupContext.withFind ctxParams]in hr.
  destruct(BlockParameterFrames.parameters p cvs(Env_find env1)ctx holes hformers hctxPure)as[hparams hlen].
  apply bind_run in hr as[[rd ms][postClasses[hclass hr]]].
  destruct(CachedBlockClassesSimulation.classes mode env1 _ calls _ p(ctxParams ctx)css rd ms postClasses hsCtors hparams hlen hclass)
    as[hsClasses[hmajorFrames[fcl hclasses]]].
  apply bind_run in hr as[[kinds[nfs st]][postPos[hpos hr]]].
  destruct(CachedBlockPositivitySimulation.block mode env1 _ calls scopes(SourceIndex.find(SourceIndex.make env1))p cvs css
    postClasses(kinds,(nfs,st))postPos(SourceIndex.make_find env1)hformers hconstructorFrames hsClasses hpos)
    as[hsPos[fp hpositivity]].
  apply bind_run in hr as[final[finalState[hseed hr]]];inversion hr;subst q out;cbn[fst snd]in *.
  set(ctxIndexed:=NestLookupContext.withFind ctx(SourceIndex.find(SourceIndex.make env1))).
  assert(hctxIndexed:blockNestCtx p cvs(SourceIndex.find(SourceIndex.make env1))=ret(ctxIndexed,holes)).
  { rewrite(NestLookupBlock.context _ _(SourceIndex.make_find env1)),hctxPure;reflexivity. }
  destruct(NestRootFrames.context env1 _ p cvs ctxIndexed holes scopes(SourceIndex.make_find env1)hformers hctxIndexed)
    as[hlookup[hholelen himages]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hctxIndexed)as[hnames[hlps[hnp[hparamlen hholes]]]].
  assert(hseedFrames:Forall(fun seed=>Forall(Frame(hiAt ctxIndexed 0))(keyArgs(fst seed)))(classSeeds ctxIndexed holes ms)).
  { apply ClassSeedFrames.classes;[exact hparamlen|exact hholelen|exact himages|rewrite hnp;exact hmajorFrames]. }
  destruct(CachedNestSeedsSimulation.seeds mode env1 _ ctxIndexed calls scopes hlookup _ st postPos final finalState hseedFrames hsPos hseed)
    as[hsFinal[fs hseeds]].
  assert(hrestore:NestLookupContext.withFind ctx(Env_find env1)=ctx).
  { rewrite <-(NestLookupBlock.context_find p cvs(Env_find env1)ctx holes hctxPure);apply NestLookupBlock.restore. }
  unfold ctxIndexed in hseeds;rewrite(NestLookupBlock.seeds _ env1 ctx _ _(SourceIndex.make_find env1)),hrestore in hseeds.
  set(fuel:=Nat.max fi(Nat.max fc(Nat.max fcl(Nat.max fp fs)))).
  exists fuel,(P.mkBlockPass env1 cvs p css sorts kinds nfs(ctxParams ctx)rd ms(stateCtorNfs final)).
  split;[reflexivity|split;[|split;assumption]].
  unfold P.checkBlockPass.
  rewrite(BlockStageRefinement.formers(ops mode fi)(ops mode fuel)(ops_mono mode fi fuel ltac:(unfold fuel;lia))env raw rec _ hinds);cbn[bind ret].
  rewrite(BlockStageRefinement.block(ops mode fc)(ops mode fuel)(ops_mono mode fc fuel ltac:(unfold fuel;lia))env1 env1 p _ _ hctors);cbn[bind ret].
  rewrite hctxPure;cbn[bind ret fst snd].
  rewrite(BlockClassRefinement.classes(ops mode fcl)(ops mode fuel)(ops_mono mode fcl fuel ltac:(unfold fuel;lia))env1 p(ctxParams ctx)css _ hclasses);cbn[bind ret fst snd].
  rewrite(BlockPositivityRefinement.block(ops mode fp)(ops mode fuel)(ops_mono mode fp fuel ltac:(unfold fuel;lia))env1(Env_find env1)p cvs css _ hpositivity);cbn[bind ret].
  rewrite(BlockPositivityRefinement.seeds(ops mode fs)(ops mode fuel)(ops_mono mode fs fuel ltac:(unfold fuel;lia))env1 ctx(classSeeds ctx holes ms)st final hseeds);reflexivity.
Qed.
End CachedBlockPassSimulation.
Print Assumptions CachedBlockPassSimulation.pass.
