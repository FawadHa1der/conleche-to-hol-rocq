(** Actual intern_ls push statements expose the checked insertion result,
    both stored tiers, and the metadata computed by the actual inline scan. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushInvoke AguaLArenaUniverseListInternCode AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListPushInvokeBounded.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushInvoke AguaLArenaUniverseListInternCode AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListPushInvokeBounded.
Unset Implicit Arguments.
Open Scope Z_scope.
Module AguaLArenaUniverseListInternPushBounded.
Local Opaque U W universeListHash universeListParam.
Theorem universe_list_push_call_persistent_bounded p fuel name table s persistent scratch d r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->
 UniverseListColumns(heap s)false persistent scratch->UniverseListPoolBounded(heap s)->
 U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 universeListProbe(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeUniverseListPush table)->step p(exec p fuel)(universeListPushCall name(W 0))s=Ok(r,final)->
 r=Normal /\UniverseListPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 0;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 pose proof(universe_list_push_persistent_bounded p name table fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d values mid persistent scratch
 Rel Bounds Slice Hash Probe Lookup Call)as Post.
 intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl Post).
Qed.
Theorem universe_list_push_call_scratch_bounded p fuel name table s on persistent scratch d r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->
 UniverseListColumns(heap s)on persistent scratch->UniverseListPoolBounded(heap s)->
 U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 universeListProbe(heap s)(W 1)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d]->
 lookup p name=Some(completeUniverseListPush table)->step p(exec p fuel)(universeListPushCall name(W 1))s=Ok(r,final)->
 r=Normal /\UniverseListPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Probe Lookup;cbn[universeListPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[W 1;locals s 0;locals s 1;locals s 2;locals s 6]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 pose proof(universe_list_push_scratch_bounded p name table fuel s(locals s 0)(locals s 1)(locals s 2)(locals s 6)d values mid on persistent scratch
 Rel Bounds Slice Hash Probe Lookup Call)as Post.
 intro Run;injection Run as Signal Output;subst r final;exact(conj eq_refl Post).
Qed.
End AguaLArenaUniverseListInternPushBounded.
Print Assumptions AguaLArenaUniverseListInternPushBounded.universe_list_push_call_persistent_bounded.
Print Assumptions AguaLArenaUniverseListInternPushBounded.universe_list_push_call_scratch_bounded.
