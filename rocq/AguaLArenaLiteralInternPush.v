(** Actual shared literal interner push statements expose the complete
    checked insertion and growth result in both stored tiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPoolReadback
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPushCode AguaLArenaLiteralPushInvoke AguaLArenaUniverseListInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPoolReadback
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPushCode AguaLArenaLiteralPushInvoke AguaLArenaUniverseListInternCode.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternPush.
Local Opaque U W literalRawHash.
Theorem literal_intern_push_call_persistent kind p fuel name s persistent scratch d r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->
 LiteralRawStore(heap s)false persistent scratch->
 literalRawProbe kind(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeLiteralPush kind)->step p(exec p fuel)(universeListPushCall name(W 0))s=Ok(r,final)->
 r=Normal /\locals final 5=count(constructorSchema CLit)(heap s)(W 0) /\
 LiteralRawStore(heap final)false (push literalRawEq persistent(kind,poolWords(heap s)(locals s 0)(locals s 1))(W 0)(decode(makeHandle(constructorSchema CLit)(W 0)(count(constructorSchema CLit)(heap s)(W 0))))) scratch.
Proof.
 intros Hash Rel Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 0;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(literal_push_persistent kind p name fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d(W 0)values mid persistent scratch
 Rel Hash Probe Lookup Call)as[Values[Locals Post]].
 subst values;intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl(conj eq_refl Post)).
Qed.
Print Assumptions literal_intern_push_call_persistent.
Theorem literal_intern_push_call_scratch kind p fuel name s on persistent scratch d r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->
 LiteralRawStore(heap s)on persistent scratch->
 literalRawProbe kind(heap s)(W 1)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeLiteralPush kind)->step p(exec p fuel)(universeListPushCall name(W 1))s=Ok(r,final)->
 r=Normal /\locals final 5=count(constructorSchema CLit)(heap s)(W 1) /\
 LiteralRawStore(heap final)on persistent (push literalRawEq scratch(kind,poolWords(heap s)(locals s 0)(locals s 1))(W 0)(decode(makeHandle(constructorSchema CLit)(W 1)(count(constructorSchema CLit)(heap s)(W 1))))).
Proof.
 intros Hash Rel Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 1;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(literal_push_scratch kind p name fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d(W 0)values mid on persistent scratch
 Rel Hash Probe Lookup Call)as[Values[Locals Post]].
 subst values;intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl(conj eq_refl Post)).
Qed.
Print Assumptions literal_intern_push_call_scratch.
End AguaLArenaLiteralInternPush.
