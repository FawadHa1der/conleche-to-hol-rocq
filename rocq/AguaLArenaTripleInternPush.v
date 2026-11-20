(** Actual triple push commands return the new index and exact updated
    store through concrete source invocation, including optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTriplePushCode AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTriplePushCode AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode.
Unset Implicit Arguments.
Module AguaLArenaTripleInternPush.
Local Opaque U W.
Theorem triple_push_call_persistent kind p fuel name s persistent scratch d r final dd:
 TripleFits kind(locals s 0)(locals s 1)(locals s 2)->TripleStore kind(heap s)false persistent scratch->
 tripleProbe kind(heap s)(W 0)(locals s 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 7;d]->
 lookup p name=Some(completeTriplePush kind)->step p(exec p fuel)(triplePushCall name(W 0))s=Ok(r,final)->
 r=Normal /\locals final 6=count(constructorSchema(tripleExprConstructor kind))(heap s)(W 0) /\
 TripleStore kind(heap final)false (push tripleEq persistent(locals s 0,locals s 1,locals s 2)dd(decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 0)(count(constructorSchema(tripleExprConstructor kind))(heap s)(W 0)))))scratch.
Proof.
 intros Fit Rel Probe Lookup;cbn[triplePushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 0;locals s 0;locals s 1;locals s 2;locals s 7]s)as[[values mid]|err]eqn:Call;
 cbn[bind];[|discriminate].
 destruct(triple_push_persistent kind p name fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 7)d dd values mid persistent scratch
 Fit Rel Probe Lookup Call)as[Values[Locals Post]].
 subst values;intro Run;injection Run as Signal Output;subst r final.
 exact(conj eq_refl(conj eq_refl Post)).
Qed.
Theorem triple_push_call_scratch kind p fuel name s on persistent scratch d r final dd:
 TripleFits kind(locals s 0)(locals s 1)(locals s 2)->TripleStore kind(heap s)on persistent scratch->
 tripleProbe kind(heap s)(W 1)(locals s 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 7;d]->
 lookup p name=Some(completeTriplePush kind)->step p(exec p fuel)(triplePushCall name(W 1))s=Ok(r,final)->
 r=Normal /\locals final 6=count(constructorSchema(tripleExprConstructor kind))(heap s)(W 1) /\
 TripleStore kind(heap final)on persistent(push tripleEq scratch(locals s 0,locals s 1,locals s 2)dd(decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 1)(count(constructorSchema(tripleExprConstructor kind))(heap s)(W 1))))).
Proof.
 intros Fit Rel Probe Lookup;cbn[triplePushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 1;locals s 0;locals s 1;locals s 2;locals s 7]s)as[[values mid]|err]eqn:Call;
 cbn[bind];[|discriminate].
 destruct(triple_push_scratch kind p name fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 7)d dd values mid on persistent scratch
 Fit Rel Probe Lookup Call)as[Values[Locals Post]].
 subst values;intro Run;injection Run as Signal Output;subst r final.
 exact(conj eq_refl(conj eq_refl Post)).
Qed.
End AguaLArenaTripleInternPush.
Print Assumptions AguaLArenaTripleInternPush.triple_push_call_persistent.
Print Assumptions AguaLArenaTripleInternPush.triple_push_call_scratch.
