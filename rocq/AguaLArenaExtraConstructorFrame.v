(** Read footprint for a constructor with one derived metadata column. The
    column, record array and hash slots may change; other reads are exact. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaAppend AguaLArenaAppendReads AguaLArenaColumnOtherObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaAppend AguaLArenaAppendReads AguaLArenaColumnOtherObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExtraConstructorFrame.
Record ExtraConstructorFrame c col m mf:Prop:={
 extra_arrays:forall a,arr a<>col->arr a<>recordArray(constructorSchema c)->arr a<>slotArray(constructorSchema c)->
   a<>tier0 1->words mf a=words m a;
 extra_control:forall i,i<>countAddress(constructorSchema c)->i<>add(countAddress(constructorSchema c))(W 1)->
   readWord mf(tier0 1)i=readWord m(tier0 1)i;
 extra_control_size:List.length(words mf(tier0 1))=List.length(words m(tier0 1))
}.
Theorem extra_frame_refl c col m:ExtraConstructorFrame c col m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem extra_frame_trans c col m middle mf:ExtraConstructorFrame c col m middle->
 ExtraConstructorFrame c col middle mf->ExtraConstructorFrame c col m mf.
Proof.
 intros[A B C][D E F];constructor;intros;[rewrite D,A by assumption|rewrite E,B by assumption|rewrite F,C];reflexivity.
Qed.
Local Opaque U W add.
Theorem column_append_extra_frame c col m mf t vs j i q:
 col<>1%nat->U t<2->ColumnAppendObservation c col m mf t vs j i q->ExtraConstructorFrame c col m mf.
Proof.
 intros Column Tier Frame.
 assert(Control:words mf(tier0 1)=words(appendRecord(constructorSchema c)m t vs j i q)(tier0 1)).
 { apply Frame;cbn[tier0 arr];[congruence|exact(fun E=>constructor_slot_not_ctl c(eq_sym E))]. }
 constructor.
 - intros a C R S NotControl;rewrite(Frame a C S);apply append_array_frame;try exact NotControl;
   intro Same;apply(f_equal arr)in Same;cbn[arr tierA]in Same;congruence.
 - intros x C0 C1;unfold readWord;rewrite Control.
   change(readWord(appendRecord(constructorSchema c)m t vs j i q)(tier0 1)x=readWord m(tier0 1)x).
   rewrite append_control by(try exact Tier;apply constructor_schema_wf).
   rewrite(proj2(eqb_false _ _));[reflexivity|].
   destruct(tier_small_cases t Tier)as[T|T];subst t;[rewrite add_zero;congruence|congruence].
 - rewrite Control;apply append_size.
Qed.
End AguaLArenaExtraConstructorFrame.
Print Assumptions AguaLArenaExtraConstructorFrame.column_append_extra_frame.
