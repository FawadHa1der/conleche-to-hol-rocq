(** Complete actual scratch lookup/append path, including full fingerprint
    collisions, exact metadata scan, and the source optional growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternPushBounded.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternPushBounded.
Unset Implicit Arguments.
Open Scope Z_scope.
Module AguaLArenaUniverseListInternScratchBounded.
Local Opaque U W universeListHash universeListParam universeListProbe.
Theorem universe_list_scratch_body_bounded p fuel table findName matchName eqName pushName sb s on persistent scratch r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->UniverseListColumns(heap s)on persistent scratch->
 UniverseListPoolBounded(heap s)->U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListScratch findName pushName sb)s=Ok(r,final)->UniverseListPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Eq Match Find Push Run;pose proof Rel as[[_[_[Persistent[Scratch[Layout0 Layout1]]]]]Columns].
 unfold universeListScratch in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 1))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_find_call p fuel findName matchName eqName(W 1)s scratch sig mid Hash Eq Match Find Scratch Layout1 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final;exact Bounds.
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 1))ready)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   assert(MissProbe:universeListProbe(heap ready)(W 1)(locals ready 0)(locals ready 1)=[W 0;W 0;locals ready 6;d])by(symmetry;exact Probe).
   destruct(universe_list_push_call_scratch_bounded p fuel pushName table ready on persistent scratch d sig after Hash Rel Bounds Slice MissProbe Push Allocated)
   as[Signal Bounded].
   subst sig;rewrite universe_list_return in Run;injection Run as Signal Output;subst r final;exact Bounded.
Qed.
End AguaLArenaUniverseListInternScratchBounded.
Print Assumptions AguaLArenaUniverseListInternScratchBounded.universe_list_scratch_body_bounded.
