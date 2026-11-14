(** The ordinary push call used by intern_nstr preserves live pool ranges. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaNamePoolBounded AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringInternCode
  AguaLArenaStringCallPool.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBounded
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringCallPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushCallPool.
Local Opaque word byte U W.
Theorem string_push_call_pool p name fuel state tier d r final on persistent scratch :
  U tier<2 -> NameStringStore(heap state)on persistent scratch -> NamePoolBounded(heap state) ->
  U(locals state 1)+U(locals state 2)<=U(poolTop(heap state)) ->
  nameStringProbe(heap state)tier(locals state 0)(locals state 1)(locals state 2)=[W 0;W 0;locals state 7;d] ->
  lookup p name=Some completeStringPush ->
  step p(exec p fuel)(stringPushCall name tier)state=Ok(r,final) -> r=Normal /\ NamePoolBounded(heap final).
Proof.
  intros Tier Store Bounds Fresh Probe Lookup;cbn[stringPushCall step evalArgs evalE bind].
  destruct(invoke p(exec p fuel)name[tier;locals state 0;locals state 1;locals state 2;locals state 3;locals state 7]state)
    as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
  pose proof(string_call_pool_bounded p name fuel state tier(locals state 0)(locals state 1)(locals state 2)
    (locals state 3)(locals state 7)d values mid on persistent scratch Tier Store Bounds Fresh Probe Lookup Call)as Bound.
  intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|exact Bound].
Qed.
Print Assumptions string_push_call_pool.
End AguaLArenaStringPushCallPool.
