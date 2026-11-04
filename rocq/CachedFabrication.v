(** The shared actual K/And fabrication checks. Scope and annotation-leaf
    guards establish every fabricated query's frame; no extra scoping premise
    is imposed on the candidate term. The verified-only certificate retains
    its cache effects and trusted mode skips precisely that certificate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall MajorPreparation CoreReduction CoreKnot
  CoreFuelMonotonicity ResultRefinement MajorRefinement SourceFrame SourceScopeAllowed
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedProofIrrelevance.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFabrication.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition certAtI mode(c:CheckCM bool):CheckCM bool:=if verifiedChecks mode then c else retC true.
Definition checkedFabricationI mode r d tmaj major fab:CheckCM Expr:=
  if MajorPreparation.scopeAllowed d fab major then
    bindC(CachedCoreCalls.inferIO r d fab)(fun tfab=>
    bindC(CachedCoreCalls.defeq r d tmaj tfab)(fun eq=>if eq then
      bindC(certAtI mode(CachedProofIrrelevance.proofIrrelI r d fab major))(fun ok=>
        retC(if ok then fab else major))else retC major))
  else retC major.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem certificate:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->
  certAtI mode(CachedProofIrrelevance.proofIrrelI r d a b)s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
  (if verifiedChecks mode then MajorPreparation.proofIrrel(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d a b else ret true)=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold certAtI in hr;destruct(verifiedChecks mode).
  - exact(CachedProofIrrelevance.simulation mode env r calls s d a b v out hs ha hb hr).
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
Qed.
Lemma certificate_mono:forall f F,f<=F ->forall d a b v,
  (if verifiedChecks mode then MajorPreparation.proofIrrel(CoreReduction.majorCalls(CoreKnot.pureKnot mode f))env d a b else ret true)=ret v ->
  (if verifiedChecks mode then MajorPreparation.proofIrrel(CoreReduction.majorCalls(CoreKnot.pureKnot mode F))env d a b else ret true)=ret v.
Proof.
  intros f F h d a b;destruct(verifiedChecks mode);[|auto].
  apply MajorRefinement.proof_irrelevance;apply MajorRefinement.major_calls;apply CoreFuelMonotonicity.all_slots;exact h.
Qed.
Theorem simulation:forall s d tm major fab v out,CSOK mode env s ->Frame d tm ->Frame d major ->
  checkedFabricationI mode r d tm major fab s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
  MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d tm major fab=ret v.
Proof.
  intros s d tm major fab v out hs htm hm hr;unfold checkedFabricationI in hr.
  destruct(MajorPreparation.scopeAllowed d fab major)eqn:hscope.
  - pose proof(proj1(SourceScopeAllowed.frame d fab major hscope hm))as hf.
    unfold bindC in hr;apply bind_ok in hr as[[tfab s1][h1 hr]];cbn[fst snd]in hr.
    destruct(CachedFramedCalls.inferenceIO mode env r calls s d fab hs hf tfab s1 h1)as[hs1[hft[f1 hp1]]].
    apply bind_ok in hr as[[eq s2][h2 hr]];cbn[fst snd]in hr.
    destruct(CachedFramedCalls.comparison mode env r calls s1 d tm tfab hs1 htm hft eq s2 h2)as[hs2[f2 hp2]].
    destruct eq.
    + apply bind_ok in hr as[[ok s3][h3 hr]];cbn[fst snd]in hr.
      destruct(certificate s2 d fab major ok s3 hs2 hf hm h3)as[hs3[f3 hp3]].
      inversion hr;subst v s3;split;[exact hs3|split;[destruct ok;assumption|]].
      exists(Nat.max f1(Nat.max f2 f3));unfold MajorPreparation.checkedFabrication;rewrite hscope.
      cbn[CoreReduction.majorCalls MajorPreparation.inferOnly MajorPreparation.fullOps CoreReduction.checkerOps opDefEq].
      rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots f1(Nat.max f1(Nat.max f2 f3))ltac:(lia)mode)env d fab tfab hp1);cbn[bind ret].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots f2(Nat.max f1(Nat.max f2 f3))ltac:(lia)mode)env d tm tfab true hp2);cbn[bind ret].
      rewrite(certificate_mono f3(Nat.max f1(Nat.max f2 f3))ltac:(lia)d fab major ok hp3);destruct ok;reflexivity.
    + inversion hr;subst;split;[exact hs2|split;[exact hm|exists(Nat.max f1 f2)]].
      unfold MajorPreparation.checkedFabrication;rewrite hscope.
      cbn[CoreReduction.majorCalls MajorPreparation.inferOnly MajorPreparation.fullOps CoreReduction.checkerOps opDefEq].
      rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots f1(Nat.max f1 f2)(Nat.le_max_l f1 f2)mode)env d fab tfab hp1);cbn[bind ret].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots f2(Nat.max f1 f2)(Nat.le_max_r f1 f2)mode)env d tm tfab false hp2);reflexivity.
  - inversion hr;subst;split;[exact hs|split;[exact hm|exists 0]].
    unfold MajorPreparation.checkedFabrication;rewrite hscope;reflexivity.
Qed.
End Simulation.
End CachedFabrication.
Print Assumptions CachedFabrication.simulation.
