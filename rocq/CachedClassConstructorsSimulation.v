(** Actual class constructor validation and complete class rows. Pure
    readers leave the cache unchanged; field comparisons use derived
    canonical frames and join at one finite pure fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame ClassOpenersFrames
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBlockRecCheck
  CachedBlockQueries CachedClassFieldsSimulation BlockGeneratedRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassConstructorsSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI)(tys:list Expr).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis types:Forall(Frame 0)tys.
Theorem ctor:forall s p rd ms c ca value out,CSOK mode env s->Forall ClassOpenersFrames.Opened ms->
  K.classCtorOf(CachedBlockQueries.operations r)(SourceIndex.make env)p tys rd ms c ca s=ret(value,out)->
  CSOK mode env out/\exists fuel,classCtorOf(ops mode fuel)env p tys rd ms c ca=ret value.
Proof.
  intros s p rd ms c ca value out hs hm hr;unfold K.classCtorOf in hr.
  apply bind_run in hr as[e0[post[he hr]]];apply lift_run in he as[he hstate];subst post.
  apply bind_run in hr as[q[post[hq hr]]];apply lift_run in hq as[hq hstate];subst post.
  apply bind_run in hr as[oq[post[ho hr]]];apply lift_run in ho as[ho hstate];subst post.
  apply bind_run in hr as[ks[post[hk hr]]];apply lift_run in hk as[hk hstate];subst post.
  apply bind_run in hr as[[][post[hfields hr]]].
  apply bind_run in hr as[tyd[final[ht hr]]];apply lift_run in ht as[ht hstate];subst final;inversion hr;subst value out.
  destruct(CachedClassFieldsSimulation.fields mode env r tys calls types ks s p ms(fst oq)_ 0 post hs hm hfields)as[hp[f hf]].
  split;[exact hp|exists f];unfold classCtorOf;rewrite he;cbn[bind ret];rewrite hq;cbn[bind ret];rewrite ho;cbn[bind ret];rewrite hk;cbn[bind ret].
  unfold CachedClassFieldsSimulation.ops in hf;fold(ops mode f)in hf.
  rewrite hf;cbn[bind ret];rewrite ht;reflexivity.
Qed.
Theorem row:forall cs s p rd ms c value out,CSOK mode env s->Forall ClassOpenersFrames.Opened ms->
  K.classCtorsOf(CachedBlockQueries.operations r)(SourceIndex.make env)p tys rd ms c cs s=ret(value,out)->
  CSOK mode env out/\exists fuel,classCtorsOf(ops mode fuel)env p tys rd ms c cs=ret value.
Proof.
  intro cs;induction cs as[|ca cs ih];intros s p rd ms c value out hs hm hr;cbn[K.classCtorsOf K.resultMapM]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[x[post[hx hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst value out.
    destruct(ctor s p rd ms c ca x post hs hm hx)as[hp[f hf]].
    destruct(ih post p rd ms c rest final hp hm ht)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[classCtorsOf resultMapM].
    rewrite(BlockGeneratedRefinement.ctor(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))env p tys rd ms c ca x hf);cbn[bind ret].
    pose proof(BlockGeneratedRefinement.ctors(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))env p tys rd ms c cs rest hg)as hrest.
    rewrite hrest;reflexivity.
Qed.
Theorem rows:forall targets s p rd ms c value out,CSOK mode env s->Forall ClassOpenersFrames.Opened ms->
  K.classesCtors(CachedBlockQueries.operations r)(SourceIndex.make env)p tys rd ms c targets s=ret(value,out)->
  CSOK mode env out/\exists fuel,classesCtors(ops mode fuel)env p tys rd ms c targets=ret value.
Proof.
  intro targets;induction targets as[|m targets ih];intros s p rd ms c value out hs hm hr;cbn[K.classesCtors]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[xs[post[hxs hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst value out.
    destruct(row(majorCtors m)s p rd ms c xs post hs hm hxs)as[hp[f hf]].
    destruct(ih post p rd ms(S c)rest final hp hm ht)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[classesCtors].
    rewrite(BlockGeneratedRefinement.ctors(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))env p tys rd ms c(majorCtors m)xs hf);cbn[bind ret].
    rewrite(BlockGeneratedRefinement.all_ctors(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))targets env p tys rd ms(S c)rest hg);reflexivity.
Qed.
End Simulation.
End CachedClassConstructorsSimulation.
Print Assumptions CachedClassConstructorsSimulation.rows.
