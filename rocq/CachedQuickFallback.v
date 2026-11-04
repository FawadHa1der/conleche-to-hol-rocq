(** The source's quick equality option: both Some true and Some false
    return immediately; only None executes the subsequent cache state. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreDefEq CoreKnot ResultRefinement EqualityRefinement CoreFuelMonotonicity
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedQuickEquality.
Unset Implicit Arguments.
Module CachedQuickFallback.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition runI mode r d a b(next:CheckCM bool):CheckCM bool:=bindC(CachedQuickEquality.quickI mode r d a b)(fun q=>
  match q with Some v=>retC v|None=>next end).
Definition run mode r env d a b(next:Result bool):Result bool:=q<-CoreDefEq.quickDefEq mode r env d a b;;
  match q with Some v=>ret v|None=>next end.
Lemma refines:forall p q,CallsRefine p q ->forall mode env d a b next next',Refines next next' ->
  Refines(run mode p env d a b next)(run mode q env d a b next').
Proof. intros;unfold run;apply bind_refines;[apply EqualityRefinement.quick;assumption|intro opt;destruct opt;[apply reflexive|assumption]]. Qed.
Theorem simulation:forall mode env r,CachedFramedCalls.Related mode env r ->forall d a b next(nextPure:nat->Result bool),
  (forall f F,f<=F ->Refines(nextPure f)(nextPure F)) ->
  (forall s v out,CSOK mode env s ->next s=ret(v,out) ->CSOK mode env out /\exists f,nextPure f=ret v) ->
  forall s v out,CSOK mode env s ->Frame d a ->Frame d b ->runI mode r d a b next s=ret(v,out) ->
  CSOK mode env out /\exists f,run mode(CoreKnot.pureKnot mode f)env d a b(nextPure f)=ret v.
Proof.
  intros mode env r calls d a b next nextPure mono sim s v out hs ha hb hr;unfold runI,bindC in hr.
  apply bind_ok in hr as[[q post][hq hr]];cbn[fst snd]in hr.
  destruct(CachedQuickEquality.simulation mode env r calls s d a b q post hs ha hb hq)as[hp[fq hpq]];destruct q as[answer|].
  - inversion hr;subst;split;[exact hp|exists fq;unfold run;rewrite hpq;reflexivity].
  - destruct(sim post v out hp hr)as[ho[fn hpn]];split;[exact ho|exists(Nat.max fq fn)];unfold run.
    rewrite(EqualityRefinement.quick _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fn)(Nat.le_max_l fq fn)mode)mode env d a b None hpq);cbn[bind ret].
    exact(mono fn(Nat.max fq fn)(Nat.le_max_r fq fn)v hpn).
Qed.
End CachedQuickFallback.
Print Assumptions CachedQuickFallback.simulation.
