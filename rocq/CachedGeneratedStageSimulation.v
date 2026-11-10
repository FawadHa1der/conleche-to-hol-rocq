(** Complete actual cached generated-recursion stage. Every class/type
    query and the bare-recursion rule overlay use derived frames and
    syntactic backing; all successful runs join at one finite pure fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame SourceIndex
  CachedState CachedInvariant CachedExecutable CachedDeclarationChecks CachedBlockOps CachedBlockRecCheck CachedBlockQueries
  CachedBlockStatic CachedPureEffects ClassOpenersFrames CachedClassFormerEffects CachedClassNormalsSimulation
  CachedClassConstructorsSimulation CachedGeneratedTypesSimulation CachedGeneratedRulesSimulation CachedRuleQueries
  CachedBareRecursorsStatic BlockGeneratedRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGeneratedStageSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Ltac pure_unit h run:=let post:=fresh "post" in let he:=fresh "he" in
  apply bind_run in run as[[][post[h run]]];apply lift_run in h as[h he];subst post.
Theorem generated:forall mode cachedFuel env s p nested params table rd initial cvs block value out,
  CachedBlockStatic.Holds env->CSOK mode env s->Forall(fun cv=>Frame 0(cv_type cv))cvs->
  Forall ClassOpenersFrames.Opened initial->
  K.genRecCheck(K.shadow mode cachedFuel)(SourceIndex.make env)p nested params table rd initial cvs block s=ret(value,out)->
  CSOK mode env out/\flushed out=out/\exists fuel,genRecCheck(ops mode fuel)env p nested params table rd initial cvs block=ret value.
Proof.
  intros mode cachedFuel env s p nested params table rd initial cvs block value out hstatic hs hc hi hr.
  pose proof(CachedBlockStatic.related env hstatic mode cachedFuel)as calls.
  assert(htypes:Forall(Frame 0)(map cv_type cvs))by(apply Forall_map;exact hc).
  unfold K.genRecCheck in hr;cbn[K.shadow K.opsAt K.opsRuleR K.flush K.ruleEnv]in hr.
  pure_unit hpins hr.
  apply bind_run in hr as[stream[postStream[hstream hr]]].
  destruct(CachedGeneratedTypesSimulation.stream mode env _ calls(B.bs_recs p)s stream postStream hs hstream)as[hsStream[hstreamFrames[fstream hpstream]]].
  pure_unit hnonempty hr;pure_unit helim hr.
  apply bind_run in hr as[ms[postNormals[hnormals hr]]].
  destruct(CachedClassNormalsSimulation.classes mode env _(map cv_type cvs)calls htypes initial postStream p table ms postNormals hsStream hi hnormals)
    as[hsNormals[hopeners[fnormals hpnormals]]].
  apply bind_run in hr as[ctors[postCtors[hctors hr]]].
  destruct(CachedClassConstructorsSimulation.rows mode env _(map cv_type cvs)calls htypes ms postNormals p rd ms 0 ctors postCtors hsNormals hopeners hctors)
    as[hsCtors[fctors hpctors]].
  pure_unit hminor hr.
  apply bind_run in hr as[tys[postRead[hread hr]]].
  destruct(CachedPureEffects.success _ _ _(CachedClassFormerEffects.formers env cvs ms)postCtors tys postRead hread)as[hpread he];subst postRead.
  set(g0:=mkClassGen(B.bs_nP p)params ms tys(readSlots rd)ctors(structElimLevel(B.bs_elim p)(B.bs_large p))[])in *.
  apply bind_run in hr as[pre[postPrefix[hprefix hr]]];apply lift_run in hprefix as[hprefix he];subst postPrefix.
  set(g:=genWithPrefix g0 pre)in *.
  apply bind_run in hr as[gens[postTypes[htype hr]]].
  destruct(CachedGeneratedTypesSimulation.rec_types mode env _ calls(B.bs_recs p)stream(readClasses rd)postCtors g(B.blockK p)gens postTypes
    hsCtors hstreamFrames htype)as[hsTypes[hgenFrames[ftypes hptypes]]].
  apply bind_run in hr as[[][postFlush[hflush hr]]];inversion hflush;subst postFlush.
  apply bind_run in hr as[result[postRules[hrules hr]]];apply bind_run in hr as[[][postFinal[hflush' hr]]];inversion hflush';subst postFinal.
  inversion hr;subst result out.
  set(envR:=classFeR p ms gens(readClasses rd)env).
  set(feR:=K.classFeROvl p ms gens(readClasses rd)(SourceIndex.make env)).
  pose proof(CachedBareRecursorsStatic.related _ env p g(B.blockK p)stream(readClasses rd)gens ms hstatic hptypes mode cachedFuel)as ruleCalls.
  rewrite CachedRuleQueries.actual in hrules.
  destruct(CachedGeneratedRulesSimulation.recursors mode env envR(SourceIndex.make env)feR _
    (SourceIndex.make_find env)(K.overlay_lookup p ms gens(readClasses rd)env)ruleCalls
    gens(readClasses rd)(flushed postTypes)g(classRecOf(readClasses rd)gens)value postRules
    (CachedInvariant.flush mode env mode env postTypes hsTypes)hrules)as[hsRules[hrhs[frules hprules]]].
  split;[exact(CachedInvariant.flush mode env mode env postRules hsRules)|split;[apply flushed_idempotent|]].
  set(fuel:=Nat.max fstream(Nat.max fnormals(Nat.max fctors(Nat.max ftypes frules))));exists fuel.
  unfold genRecCheck;rewrite hpins;cbn[bind ret].
  rewrite(BlockGeneratedRefinement.stream(ops mode fstream)(ops mode fuel)(ops_mono mode fstream fuel ltac:(unfold fuel;lia))(B.bs_recs p)env stream hpstream);cbn[bind ret].
  rewrite hnonempty;cbn[bind ret];rewrite helim;cbn[bind ret].
  rewrite(BlockGeneratedRefinement.class_normals(ops mode fnormals)(ops mode fuel)(ops_mono mode fnormals fuel ltac:(unfold fuel;lia))initial env p(map cv_type cvs)table ms hpnormals);cbn[bind ret].
  rewrite(BlockGeneratedRefinement.all_ctors(ops mode fctors)(ops mode fuel)(ops_mono mode fctors fuel ltac:(unfold fuel;lia))ms env p(map cv_type cvs)rd ms 0 ctors hpctors);cbn[bind ret].
  rewrite hminor;cbn[bind ret];rewrite hpread;cbn[bind ret];fold g0.
  rewrite hprefix;cbn[bind ret];fold g.
  rewrite(BlockGeneratedRefinement.rec_types(ops mode ftypes)(ops mode fuel)(ops_mono mode ftypes fuel ltac:(unfold fuel;lia))(B.bs_recs p)env g(B.blockK p)stream(readClasses rd)gens hptypes);cbn[bind ret];fold envR.
  exact(BlockGeneratedRefinement.rec_rules(ops mode frules)(ops mode fuel)(ops_mono mode frules fuel ltac:(unfold fuel;lia))gens(readClasses rd)env envR g(classRecOf(readClasses rd)gens)value hprules).
Qed.
End CachedGeneratedStageSimulation.
Print Assumptions CachedGeneratedStageSimulation.generated.
