(** Complete actual scratch lookup/append path, including full fingerprint
    collisions, both discriminator kinds and the source optional growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation
 AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaLiteralInternFind AguaLArenaLiteralInternPush.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation
 AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaLiteralInternFind AguaLArenaLiteralInternPush.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternScratch.
Local Opaque U W literalRawHash literalRawProbe.
Theorem literal_intern_scratch_body kind p fuel findName matchName eqName pushName sb s on persistent scratch r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->LiteralRawStore(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactLiteralMatch kind eqName)->
 lookup p findName=Some(exactLiteralFind matchName)->lookup p pushName=Some(completeLiteralPush kind)->
 step p(exec p fuel)(universeListScratch findName pushName sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\
 ((exists i,value=add sb i /\find literalRawEq scratch(kind,poolWords(heap s)(locals s 0)(locals s 1))=
   Some(decode(makeHandle(constructorSchema CLit)(W 1)i)) /\heap final=heap s) \/
  (value=add sb(count(constructorSchema CLit)(heap s)(W 1)) /\
   find literalRawEq scratch(kind,poolWords(heap s)(locals s 0)(locals s 1))=None /\
   LiteralRawStore(heap final)on persistent
    (push literalRawEq scratch(kind,poolWords(heap s)(locals s 0)(locals s 1))(W 0)
     (decode(makeHandle(constructorSchema CLit)(W 1)(count(constructorSchema CLit)(heap s)(W 1))))))).
Proof.
 intros Hash Rel Eq Match Find Push Run;pose proof Rel as[_[_[Persistent[Scratch[Layout0 Layout1]]]]].
 unfold universeListScratch in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 1))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(literal_intern_find_call kind p fuel findName matchName eqName(W 1)s scratch sig mid Hash Eq Match Find Scratch Layout1 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final.
   exists(add sb i);split;[reflexivity|left;exists i;exact(conj eq_refl(conj Found eq_refl))].
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 1))ready)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   assert(MissProbe:literalRawProbe kind(heap ready)(W 1)(locals ready 0)(locals ready 1)=[W 0;W 0;locals ready 6;d])by(symmetry;exact Probe).
   destruct(literal_intern_push_call_scratch kind p fuel pushName ready on persistent scratch d sig after Hash Rel MissProbe Push Allocated)
   as[Signal[Index Updated]].
   subst sig;rewrite universe_list_return,Index in Run;injection Run as Signal Output;subst r final.
   exists(add sb(count(constructorSchema CLit)(heap s)(W 1)));split;[reflexivity|right;exact(conj eq_refl(conj Missing Updated))].
Qed.
End AguaLArenaLiteralInternScratch.
Print Assumptions AguaLArenaLiteralInternScratch.literal_intern_scratch_body.
