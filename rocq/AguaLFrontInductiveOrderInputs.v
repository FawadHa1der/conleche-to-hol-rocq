(** The output-only write invariant derives every retained original input
    needed by the real constructor checks and the outer type traversal. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveMapState AguaLFrontInductiveWorkCode AguaLFrontInductiveVectorOwnership AguaLFrontInductiveVectorLifetime
 AguaLFrontInductiveOrderProtected AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveMapState AguaLFrontInductiveWorkCode AguaLFrontInductiveVectorOwnership AguaLFrontInductiveVectorLifetime
 AguaLFrontInductiveOrderProtected AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderInputs.
Theorem order_input_state names levels lists graph persistent scratch original current output capacity handles nameHandles levelHandles raw:
 OrderProtected original current output capacity->TenSourceState names levels lists graph persistent scratch original handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch current handles nameHandles levelHandles raw.
Proof. intros Protected State;eapply map_source_state;[exact(order_original_frame _ _ _ _ Protected)|exact State]. Qed.
Theorem order_input_types original current output capacity base records:
 OrderProtected original current output capacity->TypeVector original base records->TypeVector current base records.
Proof.
 intros Protected Vector;eapply type_vector_list_growth;[exact Vector|exact(proj1(proj2(order_output_owned _ _ _ _ Protected)))|
 exact(order_protected_growth _ _ _ _ Protected)|exact(order_original_prefix _ _ _ _ Protected)|exact(order_original_frame _ _ _ _ Protected)].
Qed.
Theorem order_input_ctors original current output capacity base records:
 OrderProtected original current output capacity->CtorVector original base records->CtorVector current base records.
Proof. intros Protected Vector;eapply ctor_vector_list_frame;[exact Vector|exact(order_original_frame _ _ _ _ Protected)]. Qed.
Theorem order_input_recs original current output capacity base records:
 OrderProtected original current output capacity->RecVector original base records->RecVector current base records.
Proof.
 intros Protected Vector;eapply rec_vector_list_growth;[exact Vector|exact(proj1(proj2(order_output_owned _ _ _ _ Protected)))|
 exact(order_protected_growth _ _ _ _ Protected)|exact(order_original_prefix _ _ _ _ Protected)|exact(order_original_frame _ _ _ _ Protected)].
Qed.
Theorem order_input_names names levels lists graph persistent scratch original current output capacity handles nameHandles levelHandles raw base values:
 OrderProtected original current output capacity->TenSourceState names levels lists graph persistent scratch original handles nameHandles levelHandles raw->
 VectorOwned original base(List.length values)->NameVector original base values->NameVector current base values.
Proof.
 intros Protected State Owned Vector;eapply owned_name_vector_retained;[exact State|eapply order_input_state;[exact Protected|exact State]|exact Owned|exact Vector|exact(order_original_prefix _ _ _ _ Protected)].
Qed.
Theorem order_input_expressions names levels lists graph persistent scratch original current output capacity handles nameHandles levelHandles raw base values:
 OrderProtected original current output capacity->TenSourceState names levels lists graph persistent scratch original handles nameHandles levelHandles raw->
 VectorOwned original base(List.length values)->ExprVector levels original base values->ExprVector levels current base values.
Proof.
 intros Protected State Owned Vector;eapply owned_expression_vector_retained;[exact State|eapply order_input_state;[exact Protected|exact State]|exact Owned|exact Vector|exact(order_original_prefix _ _ _ _ Protected)].
Qed.
End AguaLFrontInductiveOrderInputs.
Print Assumptions AguaLFrontInductiveOrderInputs.order_input_names.
