(** Complete actual class-reading and major-validation simulation. The
    class-key guards supply the hereditary frames used by cached calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedBlockRecCheck CachedBlockQueries CachedPureEffects CachedClassReadEffects
  CachedClassMajorsSimulation ClassParameterFrames BlockLookupCongruence SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockClassesSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Theorem keys:forall inputs np params outputs,Forall(Frame np)params->length params=np->
  resultMapM(classKeyOf np params)inputs=ret outputs->Forall(fun k=>Forall(Frame np)(classArgs k))outputs.
Proof.
  intro inputs;induction inputs as[|k inputs ih];intros np params outputs hp hl hr;cbn[resultMapM]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[key[hk hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst outputs.
    constructor;[eapply ClassParameterFrames.key;eassumption|eapply ih;eassumption].
Qed.
Theorem classes:forall mode env r,CachedFramedCalls.Related mode env r->forall s p params ctors rd ms out,
  CSOK mode env s->Forall(Frame(B.bs_nP p))params->length params=B.bs_nP p->
  K.checkBlockClasses(CachedBlockQueries.operations r)(SourceIndex.make env)p params ctors s=ret((rd,ms),out)->
  CSOK mode env out/\Forall(fun m=>Forall(Frame(B.bs_nP p))(majorArgs m))ms/\
  exists fuel,checkBlockClasses(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env p params ctors=ret(rd,ms).
Proof.
  intros mode env r calls s p params ctors rd ms out hs hp hlen hr;unfold K.checkBlockClasses in hr.
  assert(hread:classRead(B.bs_nP p)(K.classNPcOf p(SourceIndex.make env))(B.bs_recs p)=
    classRead(B.bs_nP p)(classNPcOf p env)(B.bs_recs p)).
  { apply BlockLookupCongruence.reader;intro n;unfold K.classNPcOf,classNPcOf;rewrite SourceIndex.make_find;reflexivity. }
  rewrite hread in hr;apply bind_run in hr as[rd'[post[hd hr]]];apply lift_run in hd as[hd he];subst post.
  apply bind_run in hr as[ks[post[hk hr]]].
  destruct(CachedPureEffects.success _ _ _
    (CachedClassReadEffects.maps _ _ (K.classKeyOf(B.bs_nP p)params)(classKeyOf(B.bs_nP p)params)
      ltac:(intro;apply CachedPureEffects.lifts)(classes rd'))s ks post hk)as[hk' he];subst post.
  pose proof(keys(classes rd')(B.bs_nP p)params ks hp hlen hk')as hkeys.
  apply bind_run in hr as[majors[post[hm hr]]];apply bind_run in hr as[[][final[hg hr]]].
  apply lift_run in hg as[hg he];subst final;inversion hr;subst rd' majors out.
  destruct(CachedClassMajorsSimulation.majors mode env r calls ks s p ctors params ms post hs hp hkeys hm)as[ho[hframes[fuel hf]]].
  split;[exact ho|split;[exact hframes|exists fuel]].
  unfold checkBlockClasses;rewrite hd;cbn[bind ret];rewrite hk';cbn[bind ret];rewrite hf;cbn[bind ret];rewrite hg;reflexivity.
Qed.
End CachedBlockClassesSimulation.
Print Assumptions CachedBlockClassesSimulation.classes.
