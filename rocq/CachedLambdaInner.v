(** Actual lambda body comparison at the full certificate grade. The body
    comparison runs first; only verified mode then infers both body types
    and compares them. The queried terms are scoped at depth+1. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreDefEq CoreKnot
  CoreFuelMonotonicity ResultRefinement SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls.
Unset Implicit Arguments.
Module CachedLambdaInner.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition innerI mode r d b1 b2:CheckCM bool:=
  bindC(CachedCoreCalls.defeq r(S d)b1 b2)(fun ok=>if ok then if verifiedChecks mode then
    bindC(CachedCoreCalls.infer r(S d)b1)(fun t1=>
    bindC(CachedCoreCalls.infer r(S d)b2)(fun t2=>CachedCoreCalls.defeq r(S d)t1 t2))
    else retC true else retC false).
Theorem simulation:forall mode env r,CachedFramedCalls.Related mode env r ->
  forall s d b1 b2 v out,CSOK mode env s ->Frame(S d)b1 ->Frame(S d)b2 ->innerI mode r d b1 b2 s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.defeqLamsInner mode(CoreKnot.pureKnot mode fuel)env d b1 b2=ret v.
Proof.
  intros mode env r calls s d b1 b2 v out hs hb1 hb2 hr;unfold innerI,bindC in hr.
  apply bind_ok in hr as[[ok s1][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.comparison mode env r calls s(S d)b1 b2 hs hb1 hb2 ok s1 hc)as[hs1[fc hpc]].
  destruct ok.
  - destruct(verifiedChecks mode)eqn:hv.
    + apply bind_ok in hr as[[t1 s2][hi1 hr]];cbn[fst snd]in hr.
      destruct(CachedFramedCalls.inference mode env r calls s1(S d)b1 hs1 hb1 t1 s2 hi1)as[hs2[ht1[f1 hp1]]].
      apply bind_ok in hr as[[t2 s3][hi2 hr]];cbn[fst snd]in hr.
      destruct(CachedFramedCalls.inference mode env r calls s2(S d)b2 hs2 hb2 t2 s3 hi2)as[hs3[ht2[f2 hp2]]].
      destruct(CachedFramedCalls.comparison mode env r calls s3(S d)t1 t2 hs3 ht1 ht2 v out hr)as[ho[fe hpe]].
      split;[exact ho|exists(Nat.max fc(Nat.max f1(Nat.max f2 fe)))];unfold CoreDefEq.defeqLamsInner.
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc(Nat.max f1(Nat.max f2 fe)))ltac:(lia)mode)env(S d)b1 b2 true hpc);cbn[bind ret];rewrite hv.
      rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots f1(Nat.max fc(Nat.max f1(Nat.max f2 fe)))ltac:(lia)mode)env(S d)b1 t1 hp1);cbn[bind ret].
      rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots f2(Nat.max fc(Nat.max f1(Nat.max f2 fe)))ltac:(lia)mode)env(S d)b2 t2 hp2);cbn[bind ret].
      exact(equal_refines _ _(CoreFuelMonotonicity.all_slots fe(Nat.max fc(Nat.max f1(Nat.max f2 fe)))ltac:(lia)mode)env(S d)t1 t2 v hpe).
    + inversion hr;subst;split;[exact hs1|exists fc];unfold CoreDefEq.defeqLamsInner;cbn in hpc;rewrite hpc;cbn[bind ret];rewrite hv;reflexivity.
  - inversion hr;subst;split;[exact hs1|exists fc];unfold CoreDefEq.defeqLamsInner;cbn in hpc;rewrite hpc;reflexivity.
Qed.
End CachedLambdaInner.
Print Assumptions CachedLambdaInner.simulation.
