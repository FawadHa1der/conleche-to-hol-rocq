(** The complete parsed block remains available throughout permanent-arena
    installation. All components are retained by the actual array-68 frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductivePermanentFrame
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveOrderMemory AguaLFrontInductiveInstallInputs.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductivePermanentFrame
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveOrderMemory AguaLFrontInductiveInstallInputs.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallState.
Record InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs m:Prop:={
 installation_source:TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw;
 installation_types:TypeVector m typeBase types;
 installation_ctors:CtorVector m ctorBase ctors;
 installation_order:OrderPrefix m orderBase pointers;
 installation_recs:RecVector m recBase recs;
 installation_bytes:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus
}.
Theorem installation_inputs_frame names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs m final:
 WordStoreFrame[68]%nat m final->
 InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs m->
 InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs final.
Proof.
 intros Frame[Source Types Ctors Order Recs Bytes];constructor.
 - eapply decl_source_state;try exact Source;try reflexivity;apply permanent_declaration_frame;exact Frame.
 - eapply install_type_vector;[exact Frame|exact Types].
 - eapply install_ctor_vector;[exact Frame|exact Ctors].
 - eapply install_order_prefix;[exact Frame|exact Order].
 - eapply install_rec_vector;[exact Frame|exact Recs].
 - rewrite(word_store_bytes _ _ _ Frame);exact Bytes.
Qed.
End AguaLFrontInductiveInstallState.
Print Assumptions AguaLFrontInductiveInstallState.installation_inputs_frame.
