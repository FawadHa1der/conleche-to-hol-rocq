(** Appending a checked shared literal record retains every old allocated slice
    and establishes the exact new slice bound before hash-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaAppendControl AguaLArenaAppendOtherCount
 AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaPool AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaAppendControl AguaLArenaAppendOtherCount
 AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaPool AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralAppendBounded.
Local Opaque U W add.
Theorem literal_store_count_bound m on persistent scratch t:
 LiteralRawStore m on persistent scratch->U t<2->U(count(constructorSchema CLit)m t)<=67108864.
Proof.
 intros[_[_[[PC[PB PR]][[SC[SB SR]]Rest]]]]Tier;destruct(tier_small_cases t Tier)as[T|T];subst t;
 [rewrite PC;exact PB|rewrite SC;exact SB].
Qed.
Theorem literal_append_bounded kind m on persistent scratch t offset length hash slot:
 LiteralRawStore m on persistent scratch->LiteralPoolBounded m->U t<2->
 PushRoom(constructorSchema CLit)m t->U offset+U length<=U(poolTop m)->
 LiteralPoolBounded(appendRecord(constructorSchema CLit)m t[kind;offset;length;hash]slot
  (count(constructorSchema CLit)m t)hash).
Proof.
 intros Store Bounds Tier Room Slice;pose proof Store as[[Header _]Rest].
 set(after:=appendRecord(constructorSchema CLit)m t[kind;offset;length;hash]slot(count(constructorSchema CLit)m t)hash).
 assert(Top:poolTop after=poolTop m).
 { exact(proj2(append_outside _ m t _ slot _ hash(constructor_schema_wf CLit)Tier)). }
 assert(Count:U(count(constructorSchema CLit)after t)=U(count(constructorSchema CLit)m t)+1).
 { unfold after;rewrite append_count by(try exact Tier;try apply constructor_schema_wf;apply count_address_bound;try apply constructor_schema_wf;assumption).
   rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range(count(constructorSchema CLit)m t));
   pose proof(proj1 Room)as Cap;change(U(count(constructorSchema CLit)m t)<67108864)in Cap;unfold wordModulus;lia. }
 assert(Cap:U(count(constructorSchema CLit)m t)<1073741824).
 { pose proof(proj1 Room)as C;change(U(count(constructorSchema CLit)m t)<67108864)in C;lia. }
 intros u i U I;rewrite Top.
 destruct(Z.eq_dec(X64Words.U u)(X64Words.U t))as[Same|Different].
 - apply U_injective in Same;subst u;rewrite Count in I.
   destruct(Z.eq_dec(X64Words.U i)(X64Words.U(count(constructorSchema CLit)m t)))as[New|Old].
   + apply U_injective in New;subst i;unfold after.
     rewrite !(append_complete_field _ m t _ slot hash _ (constructor_schema_wf CLit)Room)by reflexivity;exact Slice.
   + assert(OldIndex:X64Words.U i<X64Words.U(count(constructorSchema CLit)m t))by lia.
     unfold after;rewrite !(append_field_old _ m t t _ slot _ hash i _ (constructor_schema_wf CLit)Tier Tier Cap)
      by(try reflexivity;try lia;right;intro E;subst i;contradiction).
     exact(Bounds t i Tier OldIndex).
 - assert(Separate:t<>u)by(intro E;subst u;contradiction).
   unfold after in I;rewrite append_count_other in I by(try apply constructor_schema_wf;assumption).
   pose proof(literal_store_count_bound m on persistent scratch u Store U)as OtherCap.
   unfold after;rewrite !(append_field_old _ m t u _ slot _ hash i _ (constructor_schema_wf CLit)Tier U Cap)
    by(try reflexivity;try lia;left;congruence).
   exact(Bounds u i U I).
Qed.
End AguaLArenaLiteralAppendBounded.
Print Assumptions AguaLArenaLiteralAppendBounded.literal_append_bounded.
