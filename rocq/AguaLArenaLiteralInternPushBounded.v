(** Actual literal interning push statements expose the checked insertion result,
    both stored tiers, and their exact allocated slice bounds. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralPushCode AguaLArenaLiteralPushInvoke AguaLArenaUniverseListInternCode AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralPushInvokeBounded.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralPushCode AguaLArenaLiteralPushInvoke AguaLArenaUniverseListInternCode AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralPushInvokeBounded.
Unset Implicit Arguments.
Open Scope Z_scope.
Module AguaLArenaLiteralInternPushBounded.
Local Opaque U W literalRawHash.
Theorem literal_push_call_persistent_bounded kind p fuel name s persistent scratch d r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->
 LiteralRawStore(heap s)false persistent scratch->LiteralPoolBounded(heap s)->
 U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 literalRawProbe kind(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeLiteralPush kind)->step p(exec p fuel)(universeListPushCall name(W 0))s=Ok(r,final)->
 r=Normal /\LiteralPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 0;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 pose proof(literal_push_persistent_bounded kind p name fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d values mid persistent scratch
 Rel Bounds Slice Hash Probe Lookup Call)as Post.
 intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl Post).
Qed.
Theorem literal_push_call_scratch_bounded kind p fuel name s on persistent scratch d r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->
 LiteralRawStore(heap s)on persistent scratch->LiteralPoolBounded(heap s)->
 U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 literalRawProbe kind(heap s)(W 1)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeLiteralPush kind)->step p(exec p fuel)(universeListPushCall name(W 1))s=Ok(r,final)->
 r=Normal /\LiteralPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 1;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 pose proof(literal_push_scratch_bounded kind p name fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d values mid on persistent scratch
 Rel Bounds Slice Hash Probe Lookup Call)as Post.
 intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl Post).
Qed.
End AguaLArenaLiteralInternPushBounded.
Print Assumptions AguaLArenaLiteralInternPushBounded.literal_push_call_persistent_bounded.
Print Assumptions AguaLArenaLiteralInternPushBounded.literal_push_call_scratch_bounded.
