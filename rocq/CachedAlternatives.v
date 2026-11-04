(** Stateful left-to-right equality alternatives retain the concrete cache
    produced by each failed certificate. Finite pure fuels combine by max. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall ResultRefinement CachedState CachedInvariant.
Unset Implicit Arguments.
Module CachedAlternatives.
Import BlockInstallation CachedState CachedInvariant ResultRefinement.
Definition orElseI(first next:CheckCM bool):CheckCM bool:=bindC first(fun ok=>if ok then retC true else next).
Definition orElse(first next:Result bool):Result bool:=ok<-first;;if ok then ret true else next.
Theorem simulation:forall mode env(first next:CheckCM bool)(firstPure nextPure:nat->Result bool),
  (forall f F,f<=F ->Refines(firstPure f)(firstPure F)) ->
  (forall f F,f<=F ->Refines(nextPure f)(nextPure F)) ->
  (forall s v out,CSOK mode env s ->first s=ret(v,out) ->CSOK mode env out /\exists f,firstPure f=ret v) ->
  (forall s v out,CSOK mode env s ->next s=ret(v,out) ->CSOK mode env out /\exists f,nextPure f=ret v) ->
  forall s v out,CSOK mode env s ->orElseI first next s=ret(v,out) ->
  CSOK mode env out /\exists f,orElse(firstPure f)(nextPure f)=ret v.
Proof.
  intros mode env first next fp np fm nm fs ns s v out hs hr;unfold orElseI,bindC in hr.
  apply bind_ok in hr as[[ok post][hf hr]];cbn[fst snd]in hr.
  destruct(fs s ok post hs hf)as[hp[ff hpf]];destruct ok.
  - inversion hr;subst;split;[exact hp|exists ff];unfold orElse;rewrite hpf;reflexivity.
  - destruct(ns post v out hp hr)as[ho[fn hpn]];split;[exact ho|exists(Nat.max ff fn)].
    unfold orElse;rewrite(fm ff(Nat.max ff fn)(Nat.le_max_l ff fn)false hpf);cbn[bind ret].
    exact(nm fn(Nat.max ff fn)(Nat.le_max_r ff fn)v hpn).
Qed.
End CachedAlternatives.
Print Assumptions CachedAlternatives.simulation.
