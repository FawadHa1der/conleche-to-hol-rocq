(** The actual cached former normalization/recheck path preserves cache
    backing and constructs a common finite pure telescope-and-header run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedCheckedValues
  CachedBlockInstall CachedBlockQueries CachedFormerTelescopeSimulation BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFormerNormalization.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition repair r fe cv n cv0:=bindC(K.whnfTelescope(CachedBlockQueries.operations r)fe 0 n(cv_type cv0))(fun q=>
  let cv':=mkConstantVal(cv_name cv)(cv_lparams cv)(closeTelescope(fst q)0(ESort(snd q)))in
  bindC(K.checkConstantVal(CachedBlockQueries.operations r)fe cv')(fun _=>retC(cv',snd q))).
Definition pureRepair o env cv n cv0:=bind(whnfTelescope o env 0 n(cv_type cv0))(fun q=>
  let cv':=mkConstantVal(cv_name cv)(cv_lparams cv)(closeTelescope(fst q)0(ESort(snd q)))in
  bind(checkConstantVal o env cv')(fun _=>ret(cv',snd q))).
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem repaired:forall s cv n cv0 value u out,CSOK mode env s->Frame 0(cv_type cv0)->
  repair r(SourceIndex.make env)cv n cv0 s=ret((value,u),out)->
  CSOK mode env out /\Frame 0(cv_type value) /\exists fuel,
    pureRepair(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv n cv0=ret(value,u).
Proof.
  intros s cv n cv0 value u out hs hc hr;unfold repair in hr.
  apply bind_run in hr as[[ds v][post[ht hr]]];apply bind_run in hr as[[][final[hcv hr]]].
  inversion hr;subst value u out.
  destruct(CachedFormerTelescopeSimulation.telescope mode env r calls n s 0(cv_type cv0)ds v post hs hc ht)as[hp[f hf]].
  rewrite CachedBlockQueries.pure_environment in hcv.
  destruct(CachedCheckedValues.constant mode env r calls post _ final hp hcv)as[ho[hframe[g hg]]];cbn[fst snd]in hg,hframe.
  split;[exact ho|split;[exact hframe|exists(Nat.max f g)]];unfold pureRepair.
  rewrite(CachedFormerTelescopeSimulation.monotone mode f(Nat.max f g)(Nat.le_max_l f g)env n 0(cv_type cv0)(ds,v)hf).
  cbn[bind ret fst snd];rewrite(CachedCheckedValues.constant_monotone mode g(Nat.max f g)(Nat.le_max_r f g)env _ tt hg);reflexivity.
Qed.
Theorem sum:forall s cv n cv0 value u out,CSOK mode env s->Frame 0(cv_type cv0)->
  K.checkSumTele(CachedBlockQueries.operations r)(SourceIndex.make env)cv n cv0 s=ret((value,u),out)->
  CSOK mode env out /\Frame 0(cv_type value) /\exists fuel,
    checkSumTele(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv n cv0=ret(value,u).
Proof.
  intros s cv n cv0 value u out hs hc hr;unfold K.checkSumTele in hr.
  destruct(B.stripPis n(cv_type cv0))as[[bs body]|]eqn:ht;[destruct body|].
  all:try solve[inversion hr;subst;split;[exact hs|split;[exact hc|exists 0;unfold checkSumTele;rewrite ht;reflexivity]]].
  all:change(repair r(SourceIndex.make env)cv n cv0 s=ret((value,u),out))in hr;
    destruct(repaired s cv n cv0 value u out hs hc hr)as[ho[hframe[f hf]]];
    split;[exact ho|split;[exact hframe|exists f;unfold checkSumTele;rewrite ht;exact hf]].
Qed.
End Simulation.
End CachedFormerNormalization.
Print Assumptions CachedFormerNormalization.sum.
