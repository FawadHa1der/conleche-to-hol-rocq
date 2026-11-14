(** The existing full string store relation provides both tier-count bounds
    and the concrete writable control indices used by live-range preservation. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaAppendFrames AguaLArenaNameStringRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaAppendFrames AguaLArenaNameStringRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPoolMetadata.
Local Opaque word byte U W.
Theorem string_store_count_bound m on persistent scratch : NameStringStore m on persistent scratch ->
  forall t,U t<2 -> U(count(constructorSchema CStr)m t)<=67108864.
Proof.
  intros[_[_[[Low[LBound LRest]][[High[HBound HRest]]Layout]]]]t Tier.
  destruct(tier_small_cases t Tier)as[T|T];subst t;
    [rewrite Low;exact LBound|rewrite High;exact HBound].
Qed.
Theorem string_store_control_bound m on persistent scratch : NameStringStore m on persistent scratch ->
  forall t,U t<2 -> bound(add(countAddress(constructorSchema CStr))t)(words m(tier0 1))=true.
Proof.
  intros[[Control Generation]Rest]t Tier;unfold bound;apply Z.ltb_lt;
    rewrite count_address_value by(try apply constructor_schema_wf;exact Tier);lia.
Qed.
Print Assumptions string_store_count_bound.
Print Assumptions string_store_control_bound.
End AguaLArenaStringPoolMetadata.
