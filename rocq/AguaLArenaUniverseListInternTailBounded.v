(** Persistent-first actual interning, including both open-scratch branches
    and the closed-scratch append, refines exactly four logical outcomes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush
 AguaLArenaUniverseListInternScratch AguaLArenaUniverseListInternOutcome AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternPushBounded AguaLArenaUniverseListInternScratchBounded.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush
 AguaLArenaUniverseListInternScratch AguaLArenaUniverseListInternOutcome AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternPushBounded AguaLArenaUniverseListInternScratchBounded.
Unset Implicit Arguments.
Open Scope Z_scope.
Module AguaLArenaUniverseListInternTailBounded.
Local Opaque U W universeListHash universeListParam universeListProbe.
Theorem universe_list_after_miss_bounded p fuel table findName matchName eqName pushName pb sb s on persistent scratch r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->UniverseListColumns(heap s)on persistent scratch->
 UniverseListPoolBounded(heap s)->U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 (on=false->exists d,universeListProbe(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d])->
 step p(exec p fuel)(Seq(Ite universeListOpen(universeListScratch findName pushName sb)Skip)
  (Seq(universeListPushCall pushName(W 0))(universeListReturn pb)))s=Ok(r,final)->UniverseListPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Eq Match Find Push Probe Run;pose proof Rel as[[_[Open Rest]]Columns].
 cbn[step]in Run;destruct(evalC universeListOpen s)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
 assert(On:opened=on)by(apply universe_list_open_read with(s:=s);assumption).
 subst opened;destruct on.
 - destruct(step p(exec p fuel)(universeListScratch findName pushName sb)s)as[[sig after]|err]eqn:Branch;cbn[bind]in Run;[|discriminate].
   pose proof(universe_list_scratch_body_bounded p fuel table findName matchName eqName pushName sb s true persistent scratch sig after
    Hash Rel Bounds Slice Eq Match Find Push Branch)as Bounded.
   destruct(universe_list_scratch_body p fuel table findName matchName eqName pushName sb s true persistent scratch sig after
    Hash Rel Eq Match Find Push Branch)as[value[Signal Outcome]].
   subst sig;injection Run as Signal Output;subst r final;exact Bounded.
 - cbn[step bind]in Run.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 0))s)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   destruct(Probe eq_refl)as[d MissProbe].
   destruct(universe_list_push_call_persistent_bounded p fuel pushName table s persistent scratch d sig after Hash Rel Bounds Slice MissProbe Push Allocated)
   as[Signal Bounded].
   subst sig;rewrite universe_list_return in Run;injection Run as Signal Output;subst r final;exact Bounded.
Qed.
Theorem universe_list_intern_tail_bounded p fuel table findName matchName eqName pushName pb sb s on persistent scratch r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->UniverseListColumns(heap s)on persistent scratch->
 UniverseListPoolBounded(heap s)->U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListInternTail findName pushName pb sb)s=Ok(r,final)->UniverseListPoolBounded(heap final).
Proof.
 intros Hash Rel Bounds Slice Eq Match Find Push Run;pose proof Rel as[[_[_[Persistent[Scratch[Layout0 Layout1]]]]]Columns].
 unfold universeListInternTail in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 0))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_find_call p fuel findName matchName eqName(W 0)s persistent sig mid Hash Eq Match Find Persistent Layout0 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final;exact Bounds.
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   apply(universe_list_after_miss_bounded p fuel table findName matchName eqName pushName pb sb ready on persistent scratch r final
    Hash Rel Bounds Slice Eq Match Find Push).
   + intro Closed;exists d;symmetry;exact Probe.
   + exact Run.
Qed.
End AguaLArenaUniverseListInternTailBounded.
Print Assumptions AguaLArenaUniverseListInternTailBounded.universe_list_intern_tail_bounded.
