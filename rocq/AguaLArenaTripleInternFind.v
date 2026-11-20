(** The actual find command restores the input words and exposes the exact
    fingerprint probe together with its logical hit/miss. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTripleFindReady AguaLArenaTripleFindInvoke
 AguaLArenaTripleFindLogical AguaLArenaTripleInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTripleFindReady AguaLArenaTripleFindInvoke
 AguaLArenaTripleFindLogical AguaLArenaTripleInternCode.
Unset Implicit Arguments.
Module AguaLArenaTripleInternFind.
Local Opaque U W fnvTriple.
Theorem triple_find_call kind p fuel name tier s rows r final:
 locals s 3=fnvTriple(locals s 0)(locals s 1)(locals s 2)->lookup p name=Some(exactTripleFind kind)->
 TripleTier kind(heap s)tier rows->TierLayout(constructorSchema(tripleExprConstructor kind))(heap s)tier->
 step p(exec p fuel)(tripleFindCall name tier)s=Ok(r,final)->
 exists values,r=Normal /\final=setLocs s[5%nat;6%nat;7%nat;8%nat]values /\
 values=tripleProbe kind(heap s)tier(locals s 0)(locals s 1)(locals s 2) /\
 TripleFindResult kind tier rows(locals s 0,locals s 1,locals s 2)values.
Proof.
 intros Hash Lookup Rel Layout;cbn[tripleFindCall step evalArgs evalE bind];rewrite Hash.
 destruct(invoke p(exec p fuel)name[tier;locals s 0;locals s 1;locals s 2;fnvTriple(locals s 0)(locals s 1)(locals s 2)]s)
 as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(triple_find_invoke kind p name fuel s tier(locals s 0)(locals s 1)(locals s 2)
 (fnvTriple(locals s 0)(locals s 1)(locals s 2))values mid Lookup Call)as[Values[State Nonempty]].
 destruct(triple_find_correct kind p name fuel s tier rows(locals s 0)(locals s 1)(locals s 2)values mid Lookup Rel Layout Call)as[Same Result].
 subst mid;intro Run;injection Run as Signal Output;subst r final.
 exists values;exact(conj eq_refl(conj eq_refl(conj Values Result))).
Qed.
End AguaLArenaTripleInternFind.
Print Assumptions AguaLArenaTripleInternFind.triple_find_call.
