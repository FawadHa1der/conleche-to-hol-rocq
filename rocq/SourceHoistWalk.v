(** A finite bound for the exact LIFO hoist closure. The executable walk
    uses a derived measure, and adequacy proves it always reaches the
    source while-loop's empty-stack case on bounded dependency graphs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistWalk.
Definition Target:=list(option nat).
Definition pending i slot:=match slot with None=>true|Some t=>i <? t end.
Fixpoint remaining i(target:Target):nat:=match target with
  | []=>0|t::ts=>(if pending i t then 1 else 0)+remaining i ts end.
Fixpoint mark k i(target:Target):Target:=match target,k with
  | [],_=>[]|_::ts,0=>Some i::ts|t::ts,S k'=>t::mark k' i ts end.
Lemma mark_length : forall target k i,length(mark k i target)=length target.
Proof. induction target;intros[|k]i;cbn[mark length];auto. Qed.
Lemma mark_decreases : forall target k i,k<length target ->pending i(nth k target None)=true ->
  S(remaining i(mark k i target))=remaining i target.
Proof.
  induction target as[|t ts ih];intros[|k]i hk hp;cbn[length]in hk;try lia.
  - cbn[nth]in hp;cbn[mark remaining];rewrite hp;cbn[pending];rewrite Nat.ltb_irrefl;lia.
  - cbn[nth]in hp;specialize(ih k i ltac:(lia)hp);cbn[mark remaining];destruct(pending i t);lia.
Qed.
Definition measure i degree target(stack:list nat):=remaining i target*S degree+length stack.
Fixpoint walkFuel fuel i(edges:nat->list nat)(target:Target)(stack:list nat):Target:=match fuel,stack with
  | _,[]=>target|0,_=>target|S f,k::rest=>
    if pending i(nth k target None)then walkFuel f i edges(mark k i target)(rev(edges k)++rest)
    else walkFuel f i edges target rest end.
Inductive Run i(edges:nat->list nat):Target->list nat->Target->Prop:=
  | done:forall target,Run i edges target[]target
  | skip:forall target k rest final,pending i(nth k target None)=false ->Run i edges target rest final ->
      Run i edges target(k::rest)final
  | visit:forall target k rest final,pending i(nth k target None)=true ->
      Run i edges(mark k i target)(rev(edges k)++rest)final ->Run i edges target(k::rest)final.
Theorem adequate : forall fuel i edges degree size,
  (forall k,k<size ->Forall(fun n=>n<size)(edges k) /\length(edges k)<=degree) ->
  forall target stack,length target=size ->Forall(fun n=>n<size)stack ->measure i degree target stack<=fuel ->
    Run i edges target stack(walkFuel fuel i edges target stack).
Proof.
  induction fuel as[|fuel ih];intros i edges degree size he target stack ht hs hm.
  - destruct stack as[|k rest];[constructor|unfold measure in hm;cbn[length]in hm;lia].
  - destruct stack as[|k rest];[constructor|].
    inversion hs as[|x xs hk hrest];subst x xs;cbn[walkFuel].
    destruct(pending i(nth k target None))eqn:hp.
    + apply visit;[exact hp|].
      destruct(he k hk)as[hed hlen].
      apply(ih i edges degree size he).
      * rewrite mark_length;exact ht.
      * apply Forall_app;split;[apply Forall_rev;exact hed|exact hrest].
      * pose proof(mark_decreases target k i ltac:(lia)hp)as hr.
        unfold measure in *;rewrite length_app,length_rev;cbn[length]in hm;nia.
    + apply skip;[exact hp|apply(ih i edges degree size he target rest ht hrest)].
      unfold measure in *;cbn[length]in hm;lia.
Qed.
Definition walk i degree edges target stack:=walkFuel(measure i degree target stack)i edges target stack.
Theorem complete : forall i degree size edges,
  (forall k,k<size ->Forall(fun n=>n<size)(edges k) /\length(edges k)<=degree) ->
  forall target stack,length target=size ->Forall(fun n=>n<size)stack ->
    Run i edges target stack(walk i degree edges target stack).
Proof. intros;apply adequate with(degree:=degree)(size:=size);auto. Qed.
Theorem deterministic : forall i edges target stack final,Run i edges target stack final ->
  forall other,Run i edges target stack other ->final=other.
Proof.
  intros i edges target stack final h;induction h;intros other ho;inversion ho;subst;try congruence;auto.
Qed.
Theorem run_length : forall i edges target stack final,Run i edges target stack final ->length final=length target.
Proof. intros i edges target stack final h;induction h;auto;rewrite IHh,mark_length;reflexivity. Qed.
End SourceHoistWalk.
Print Assumptions SourceHoistWalk.complete.
