(** A real intern push command inherits the actual constructor footprint;
    its slot bound is derived from the collision-aware probe result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaSlots
 AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaProtectedObservations
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushCallProtected AguaLArenaTripleInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaSlots
 AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaProtectedObservations
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushCallProtected AguaLArenaTripleInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushCommandProtected.
Local Opaque U W.
Theorem triple_push_command_protected kind p name fuel state tier d r final:
 U tier<2->TierLayout(constructorSchema(tripleExprConstructor kind))(heap state)tier->
 tripleProbe kind(heap state)tier(locals state 0)(locals state 1)(locals state 2)=[W 0;W 0;locals state 7;d]->
 lookup p name=Some(completeTriplePush kind)->step p(exec p fuel)(triplePushCall name tier)state=Ok(r,final)->
 r=Normal /\ConstructorFrame(tripleExprConstructor kind)(heap state)(heap final).
Proof.
 intros Tier Layout Probe Lookup;cbn[triplePushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[tier;locals state 0;locals state 1;locals state 2;locals state 7]state)
 as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(store_probe_free_slot(constructorSchema(tripleExprConstructor kind))(heap state)tier
 (tripleMatch kind(heap state)tier(locals state 0)(locals state 1)(locals state 2))false
 (fnvTriple(locals state 0)(locals state 1)(locals state 2))(fnvTriple(locals state 0)(locals state 1)(locals state 2))
 (locals state 7)d Layout Probe)as[Slot Free].
 pose proof(proj2(triple_push_call_protected kind p fuel name state tier(locals state 0)(locals state 1)(locals state 2)
 (locals state 7)values mid Tier Layout Slot Lookup Call))as Frame.
 intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl Frame).
Qed.
End AguaLArenaTriplePushCommandProtected.
Print Assumptions AguaLArenaTriplePushCommandProtected.triple_push_command_protected.
