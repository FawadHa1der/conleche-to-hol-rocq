(** Ordered normalization of two comparison operands. This shared prefix
    retains cheap/full core grade and proves the continuation receives two
    frames in the actual successor cache. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot ResultRefinement CoreFuelMonotonicity
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedCoreStep.
Unset Implicit Arguments.
Module CachedPairNormalization.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition runI r cheap d(next:Expr->Expr->CheckCM bool)a b:CheckCM bool:=
  bindC(CachedCoreCalls.whnfCore r cheap d a)(fun a'=>
  bindC(CachedCoreCalls.whnfCore r cheap d b)(fun b'=>next a' b')).
Definition run r env cheap d(next:Expr->Expr->Result bool)a b:Result bool:=
  a'<-CoreReduction.whnfCore r cheap env d a;;b'<-CoreReduction.whnfCore r cheap env d b;;next a' b'.
Theorem simulation:forall mode env r,CachedFramedCalls.Related mode env r ->forall cheap d next(nextPure:nat->Expr->Expr->Result bool),
  (forall f F,f<=F ->forall a b,Refines(nextPure f a b)(nextPure F a b)) ->
  (forall s a b v out,CSOK mode env s ->Frame d a ->Frame d b ->next a b s=ret(v,out) ->
    CSOK mode env out /\exists fuel,nextPure fuel a b=ret v) ->
  forall s a b v out,CSOK mode env s ->Frame d a ->Frame d b ->runI r cheap d next a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,run(CoreKnot.pureKnot mode fuel)env cheap d(nextPure fuel)a b=ret v.
Proof.
  intros mode env r calls cheap d next nextPure mono sim s a b v out hs ha hb hr;unfold runI,bindC in hr.
  apply bind_ok in hr as[[a' s1][hca hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls cheap s d a a' s1 hs ha hca)as[hs1[hfa[fa hpa]]].
  apply bind_ok in hr as[[b' s2][hcb hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls cheap s1 d b b' s2 hs1 hb hcb)as[hs2[hfb[fb hpb]]].
  destruct(sim s2 a' b' v out hs2 hfa hfb hr)as[ho[fr hpr]].
  split;[exact ho|exists(Nat.max fa(Nat.max fb fr))];unfold run.
  rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fa(Nat.max fa(Nat.max fb fr))ltac:(lia)mode)cheap env d a a' hpa);cbn[bind ret].
  rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fa(Nat.max fb fr))ltac:(lia)mode)cheap env d b b' hpb);cbn[bind ret].
  exact(mono fr(Nat.max fa(Nat.max fb fr))ltac:(lia)a' b' v hpr).
Qed.
End CachedPairNormalization.
Print Assumptions CachedPairNormalization.simulation.
