(** Complete simultaneous expression stores survive actual source-ID writes
    and the non-expression constructors used by front_init. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprPackedUpdate
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaReadFrameStores
 AguaLArenaSortStoreFrames AguaLFrontIdFrame AguaLFrontExprIdFrame AguaLFrontBasicExprStores.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprPackedUpdate
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaReadFrameStores
 AguaLArenaSortStoreFrames AguaLFrontIdFrame AguaLFrontExprIdFrame AguaLFrontBasicExprStores.
Unset Implicit Arguments.
Module AguaLFrontBasicStoreFrames.
Theorem basic_stores_nullary c graph m mf:(c=CAnon \/ c=CZero)->ConstructorFrame c m mf->BasicExprStores graph m->BasicExprStores graph mf.
Proof.
 intros Which Frame[Bvar Sort Packed];constructor.
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[apply constructor_read_frame with(c:=c);[destruct Which;subst c;discriminate|exact Frame]|exact Bvar].
 - eapply sort_store_nullary;[exact Which|exact Frame|exact Sort].
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply constructor_read_frame with(c:=c);[destruct Which;subst c;destruct k;discriminate|exact Frame].
   + exact(Packed k).
Qed.
Theorem basic_stores_name_level_id graph m mf:FrontIdFrame m mf->BasicExprStores graph m->BasicExprStores graph mf.
Proof.
 intros Frame[Bvar Sort Packed];constructor.
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[apply front_id_store_frame;exact Frame|exact Bvar].
 - apply sort_store_front_id with(m:=m);assumption.
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m);[apply front_id_store_frame;exact Frame|exact(Packed k)].
Qed.
Theorem basic_stores_expr_id graph m mf:FrontExprIdFrame m mf->BasicExprStores graph m->BasicExprStores graph mf.
Proof.
 intros Frame[Bvar Sort Packed];constructor.
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[apply front_expr_id_store_frame;exact Frame|exact Bvar].
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply front_expr_id_store_frame;exact Frame.
   + intro t;apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[arr tierA In];intuition discriminate|intro E;apply(f_equal arr)in E;discriminate].
   + exact Sort.
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m);[apply front_expr_id_store_frame;exact Frame|exact(Packed k)].
Qed.
End AguaLFrontBasicStoreFrames.
Print Assumptions AguaLFrontBasicStoreFrames.basic_stores_expr_id.
