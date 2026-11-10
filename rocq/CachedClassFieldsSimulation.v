(** Actual recursive class-field agreement. Arbitrary exported field
    syntax is guarded and canonicalized before any cached core query. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame ClassOpenersFrames
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBlockRecCheck
  CachedBlockQueries CachedClassComparisonSimulation BlockGeneratedRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassFieldsSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI)(tys:list Expr).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis types:Forall(Frame 0)tys.
Theorem k53:forall s p mc tele majDom field answer out,CSOK mode env s->ClassOpenersFrames.Opened mc->
  K.targetK53(CachedBlockQueries.operations r)(SourceIndex.make env)p tys mc tele majDom field s=ret(answer,out)->
  CSOK mode env out/\exists fuel,targetK53(ops mode fuel)env p tys mc tele majDom field=ret answer.
Proof.
  intros s p mc tele majDom field answer out hs hm hr;unfold K.targetK53 in hr;unfold targetK53.
  destruct(B.stripPis(length tele)field)as[[teleW leafW]|];try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(negb(exprListEq(map eraseFVarTys teleW)(map eraseFVarTys tele)));try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(getAppFn leafW),(getAppFn majDom);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  match type of hr with context[if ?b then _ else _]=>destruct b end;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  eapply CachedClassComparisonSimulation.class_match;[exact calls|exact hs|exact hm|apply ClassOpenersFrames.types_at;exact types|exact hr].
Qed.
Theorem nodes:forall es s p mc tele leaf fvs i out,CSOK mode env s->ClassOpenersFrames.Opened mc->
  K.classNodesAgree(CachedBlockQueries.operations r)(SourceIndex.make env)p tys mc tele leaf fvs i es s=ret(tt,out)->
  CSOK mode env out/\exists fuel,classNodesAgree(ops mode fuel)env p tys mc tele leaf fvs i es=ret tt.
Proof.
  intro es;induction es as[|e es ih];intros s p mc tele leaf fvs i out hs hm hr;cbn[K.classNodesAgree]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[field[post[hfield hr]]];apply lift_run in hfield as[hfield he];subst post.
    apply bind_run in hr as[ok[post[hk hr]]];apply bind_run in hr as[[][postGuard[hguard hr]]];apply lift_run in hguard as[hguard he];subst postGuard.
    destruct(k53 s p mc tele leaf field ok post hs hm hk)as[hp[f hf]].
    destruct(ih post p mc tele leaf fvs i out hp hm hr)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[classNodesAgree];rewrite hfield;cbn[bind ret].
    rewrite(BlockGeneratedRefinement.k53(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))env p tys mc tele leaf field ok hf);cbn[bind ret].
    rewrite hguard;cbn[bind ret].
    exact(BlockGeneratedRefinement.nodes(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))es env p tys mc tele leaf fvs i tt hg).
Qed.
Theorem fields:forall ks s p ms fvs es i out,CSOK mode env s->Forall ClassOpenersFrames.Opened ms->
  K.classFieldsAgree(CachedBlockQueries.operations r)(SourceIndex.make env)p tys ms fvs es i ks s=ret(tt,out)->
  CSOK mode env out/\exists fuel,classFieldsAgree(ops mode fuel)env p tys ms fvs es i ks=ret tt.
Proof.
  intro ks;induction ks as[|k ks ih];intros s p ms fvs es i out hs hm hr;[inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  destruct k as[|t tele];cbn[K.classFieldsAgree]in hr.
  - destruct(ih s p ms fvs es(S i)out hs hm hr)as[ho[f hf]];split;[exact ho|exists f;exact hf].
  - apply bind_run in hr as[q[post[hq hr]]];apply lift_run in hq as[hq he];subst post.
    apply bind_run in hr as[[][post[hguard hr]]];apply lift_run in hguard as[hguard he];subst post.
    apply bind_run in hr as[[][post[hn hr]]].
    destruct(nodes es s p(nth t ms defaultMajor)(fst q)(snd q)fvs i post hs(ClassOpenersFrames.nth_opened ms t hm)hn)as[hp[f hf]].
    destruct(ih post p ms fvs es(S i)out hp hm hr)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[classFieldsAgree];rewrite hq;cbn[bind ret];rewrite hguard;cbn[bind ret].
    rewrite(BlockGeneratedRefinement.nodes(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))es env p tys(nth t ms defaultMajor)(fst q)(snd q)fvs i tt hf);cbn[bind ret].
    exact(BlockGeneratedRefinement.fields(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))ks env p tys ms fvs es(S i)tt hg).
Qed.
End Simulation.
End CachedClassFieldsSimulation.
Print Assumptions CachedClassFieldsSimulation.fields.
