(** Actual intern_ls push statements expose the checked insertion result,
    both stored tiers, and the metadata computed by the actual inline scan. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushInvoke AguaLArenaUniverseListInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushInvoke AguaLArenaUniverseListInternCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternPush.
Local Opaque U W universeListHash universeListParam.
Theorem universe_list_push_call_persistent p fuel name table s persistent scratch d r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->
 UniverseListColumns(heap s)false persistent scratch->
 universeListProbe(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeUniverseListPush table)->step p(exec p fuel)(universeListPushCall name(W 0))s=Ok(r,final)->
 r=Normal /\locals final 5=count(constructorSchema CLevels)(heap s)(W 0) /\
 UniverseListColumns(heap final)false (push universeListEq persistent(poolWords(heap s)(locals s 0)(locals s 1))(universeListParam table(heap s)(locals s 0)(locals s 1))(decode(makeHandle(constructorSchema CLevels)(W 0)(count(constructorSchema CLevels)(heap s)(W 0))))) scratch.
Proof.
 intros Hash Rel Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 0;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(universe_list_push_persistent p name table fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d values mid persistent scratch
 Rel Hash Probe Lookup Call)as[Values[Locals Post]].
 subst values;intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl(conj eq_refl Post)).
Qed.
Print Assumptions universe_list_push_call_persistent.
Theorem universe_list_push_call_scratch p fuel name table s on persistent scratch d r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->
 UniverseListColumns(heap s)on persistent scratch->
 universeListProbe(heap s)(W 1)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeUniverseListPush table)->step p(exec p fuel)(universeListPushCall name(W 1))s=Ok(r,final)->
 r=Normal /\locals final 5=count(constructorSchema CLevels)(heap s)(W 1) /\
 UniverseListColumns(heap final)on persistent (push universeListEq scratch(poolWords(heap s)(locals s 0)(locals s 1))(universeListParam table(heap s)(locals s 0)(locals s 1))(decode(makeHandle(constructorSchema CLevels)(W 1)(count(constructorSchema CLevels)(heap s)(W 1))))).
Proof.
 intros Hash Rel Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 1;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(universe_list_push_scratch p name table fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d values mid on persistent scratch
 Rel Hash Probe Lookup Call)as[Values[Locals Post]].
 subst values;intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl(conj eq_refl Post)).
Qed.
Print Assumptions universe_list_push_call_scratch.
End AguaLArenaUniverseListInternPush.
