(** Shared IO-type normalization prefix of K, eta and And rescues. Its
    successful recursive calls have a single finite source-fuel witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity
  ResultRefinement SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls.
Unset Implicit Arguments.
Module CachedMajorTypes.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition typeI r d major:CheckCM Expr:=bindC(CachedCoreCalls.inferIO r d major)(fun tm=>CachedCoreCalls.whnf r d tm).
Definition typePure r env d major:Result Expr:=tm<-CoreReduction.inferIO r env d major;;CoreReduction.whnf r env d tm.
Lemma monotone:forall f F,f<=F ->forall mode env d major,
  Refines(typePure(CoreKnot.pureKnot mode f)env d major)(typePure(CoreKnot.pureKnot mode F)env d major).
Proof. intros;unfold typePure;pose proof(CoreFuelMonotonicity.all_slots f F H mode);steps. Qed.
Theorem simulation:forall mode env r,CachedFramedCalls.Related mode env r ->
  forall s d major v out,CSOK mode env s ->Frame d major ->typeI r d major s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,typePure(CoreKnot.pureKnot mode fuel)env d major=ret v.
Proof.
  intros mode env r calls s d major v out hs hm hr;unfold typeI,bindC in hr.
  apply bind_ok in hr as[[tm post][hi hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.inferenceIO mode env r calls s d major hs hm tm post hi)as[hp[hftm[fi hpi]]].
  destruct(CachedFramedCalls.normal mode env r calls post d tm hp hftm v out hr)as[ho[hfv[fw hpw]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max fi fw)]].
  unfold typePure;rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fw)(Nat.le_max_l fi fw)mode)env d major tm hpi);cbn[bind ret].
  exact(normal_refines _ _(CoreFuelMonotonicity.all_slots fw(Nat.max fi fw)(Nat.le_max_r fi fw)mode)env d tm v hpw).
Qed.
End CachedMajorTypes.
Print Assumptions CachedMajorTypes.simulation.
