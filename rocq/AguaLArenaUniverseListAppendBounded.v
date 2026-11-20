(** Appending a checked CLevels record retains every old allocated slice
    and establishes the exact new slice bound before hash-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaAppendControl AguaLArenaAppendOtherCount
 AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaPool AguaLArenaUniverseListRelation AguaLArenaUniverseListPoolBounded.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaAppendControl AguaLArenaAppendOtherCount
 AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaPool AguaLArenaUniverseListRelation AguaLArenaUniverseListPoolBounded.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListAppendBounded.
Local Opaque U W add.
Theorem universe_list_store_count_bound m on persistent scratch t:
 UniverseListStore m on persistent scratch->U t<2->U(count(constructorSchema CLevels)m t)<=67108864.
Proof.
 intros[_[_[[PC[PB PR]][[SC[SB SR]]Rest]]]]Tier;destruct(tier_small_cases t Tier)as[T|T];subst t;
 [rewrite PC;exact PB|rewrite SC;exact SB].
Qed.
Theorem universe_list_append_bounded m on persistent scratch t offset length hash slot:
 UniverseListStore m on persistent scratch->UniverseListPoolBounded m->U t<2->
 PushRoom(constructorSchema CLevels)m t->U offset+U length<=U(poolTop m)->
 UniverseListPoolBounded(appendRecord(constructorSchema CLevels)m t[offset;length;hash]slot
  (count(constructorSchema CLevels)m t)hash).
Proof.
 intros Store Bounds Tier Room Slice;pose proof Store as[[Header _]Rest].
 set(after:=appendRecord(constructorSchema CLevels)m t[offset;length;hash]slot(count(constructorSchema CLevels)m t)hash).
 assert(Top:poolTop after=poolTop m).
 { exact(proj2(append_outside _ m t _ slot _ hash(constructor_schema_wf CLevels)Tier)). }
 assert(Count:U(count(constructorSchema CLevels)after t)=U(count(constructorSchema CLevels)m t)+1).
 { unfold after;rewrite append_count by(try exact Tier;try apply constructor_schema_wf;apply count_address_bound;try apply constructor_schema_wf;assumption).
   rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range(count(constructorSchema CLevels)m t));
   pose proof(proj1 Room)as Cap;change(U(count(constructorSchema CLevels)m t)<67108864)in Cap;unfold wordModulus;lia. }
 assert(Cap:U(count(constructorSchema CLevels)m t)<1073741824).
 { pose proof(proj1 Room)as C;change(U(count(constructorSchema CLevels)m t)<67108864)in C;lia. }
 intros u i U I;rewrite Top.
 destruct(Z.eq_dec(X64Words.U u)(X64Words.U t))as[Same|Different].
 - apply U_injective in Same;subst u;rewrite Count in I.
   destruct(Z.eq_dec(X64Words.U i)(X64Words.U(count(constructorSchema CLevels)m t)))as[New|Old].
   + apply U_injective in New;subst i;unfold after.
     rewrite !(append_complete_field _ m t _ slot hash _ (constructor_schema_wf CLevels)Room)by reflexivity;exact Slice.
   + assert(OldIndex:X64Words.U i<X64Words.U(count(constructorSchema CLevels)m t))by lia.
     unfold after;rewrite !(append_field_old _ m t t _ slot _ hash i _ (constructor_schema_wf CLevels)Tier Tier Cap)
      by(try reflexivity;try lia;right;intro E;subst i;contradiction).
     exact(Bounds t i Tier OldIndex).
 - assert(Separate:t<>u)by(intro E;subst u;contradiction).
   unfold after in I;rewrite append_count_other in I by(try apply constructor_schema_wf;assumption).
   pose proof(universe_list_store_count_bound m on persistent scratch u Store U)as OtherCap.
   unfold after;rewrite !(append_field_old _ m t u _ slot _ hash i _ (constructor_schema_wf CLevels)Tier U Cap)
    by(try reflexivity;try lia;left;congruence).
   exact(Bounds u i U I).
Qed.
End AguaLArenaUniverseListAppendBounded.
Print Assumptions AguaLArenaUniverseListAppendBounded.universe_list_append_bounded.
