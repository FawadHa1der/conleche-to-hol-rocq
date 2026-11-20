(** Complete actual scratch lookup/append path, including full fingerprint
    collisions, exact metadata scan, and the source optional growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaUniverseListInternFind AguaLArenaUniverseListInternPush.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternScratch.
Local Opaque U W universeListHash universeListParam universeListProbe.
Theorem universe_list_scratch_body p fuel table findName matchName eqName pushName sb s on persistent scratch r final:
 locals s 2=universeListHash(poolWords(heap s)(locals s 0)(locals s 1))->UniverseListColumns(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListScratch findName pushName sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\
 ((exists i,value=add sb i /\find universeListEq scratch(poolWords(heap s)(locals s 0)(locals s 1))=
   Some(decode(makeHandle(constructorSchema CLevels)(W 1)i)) /\heap final=heap s) \/
  (value=add sb(count(constructorSchema CLevels)(heap s)(W 1)) /\
   find universeListEq scratch(poolWords(heap s)(locals s 0)(locals s 1))=None /\
   UniverseListColumns(heap final)on persistent
    (push universeListEq scratch(poolWords(heap s)(locals s 0)(locals s 1))(universeListParam table(heap s)(locals s 0)(locals s 1))
     (decode(makeHandle(constructorSchema CLevels)(W 1)(count(constructorSchema CLevels)(heap s)(W 1))))))).
Proof.
 intros Hash Rel Eq Match Find Push Run;pose proof Rel as[[_[_[Persistent[Scratch[Layout0 Layout1]]]]]Columns].
 unfold universeListScratch in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 1))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_find_call p fuel findName matchName eqName(W 1)s scratch sig mid Hash Eq Match Find Scratch Layout1 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final.
   exists(add sb i);split;[reflexivity|left;exists i;exact(conj eq_refl(conj Found eq_refl))].
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 1))ready)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   assert(MissProbe:universeListProbe(heap ready)(W 1)(locals ready 0)(locals ready 1)=[W 0;W 0;locals ready 6;d])by(symmetry;exact Probe).
   destruct(universe_list_push_call_scratch p fuel pushName table ready on persistent scratch d sig after Hash Rel MissProbe Push Allocated)
   as[Signal[Index Updated]].
   subst sig;rewrite universe_list_return,Index in Run;injection Run as Signal Output;subst r final.
   exists(add sb(count(constructorSchema CLevels)(heap s)(W 1)));split;[reflexivity|right;exact(conj eq_refl(conj Missing Updated))].
Qed.
End AguaLArenaUniverseListInternScratch.
Print Assumptions AguaLArenaUniverseListInternScratch.universe_list_scratch_body.
