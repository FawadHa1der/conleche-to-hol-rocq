(** A uniform finite evaluation budget for nested declaration validators.
    This is a semantic fuel bound, not a physical stack or runtime claim. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFuel AguaLFrontDeclCode AguaLFrontDeclLoop AguaLFrontDeclTotal
 AguaLFrontDeclProgress AguaLFrontDeclInvocation AguaLFrontDeclResult.
Import ListNotations X64Words AguaL AguaLFuel AguaLFrontDeclCode AguaLFrontDeclLoop AguaLFrontDeclTotal
 AguaLFrontDeclProgress AguaLFrontDeclInvocation AguaLFrontDeclResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclUniform.
Definition declUniformFuel budget:=Datatypes.S(Datatypes.S(Z.to_nat wordModulus)+budget).
Definition declWordValue read fields required m index:=hd(W 0)(declValue read fields required m index).
Local Opaque word U W.
Lemma decl_count_bound m index:(declCount m index<=Datatypes.S(Z.to_nat wordModulus))%nat.
Proof.
 unfold declCount,declRemaining;apply le_n_S;apply Z2Nat.inj_le;
 pose proof(U_range(locals(declInitial m index)0%nat));unfold wordModulus in *;lia.
Qed.
Lemma decl_fuel_bound m index budget:(declInvokeFuel m index budget<=declUniformFuel budget)%nat.
Proof. unfold declInvokeFuel,declUniformFuel;pose proof(decl_count_bound m index);lia. Qed.
Theorem decl_uniform p name memberName fields required read budget fuel s index:
 lookup p name=Some(exactDecl memberName fields required)->
 DeclCalls p memberName fields read(heap s)budget->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->DeclSlotProgress read fields(heap s)->
 (declUniformFuel budget<=fuel)%nat->
 invoke p(exec p fuel)name[index]s=Ok([declWordValue read fields required(heap s)index],s).
Proof.
 intros Lookup Calls Size Slot Enough;unfold declWordValue.
 rewrite <-(decl_value_single read fields required(heap s)index).
 eapply invoke_extends;[|apply(decl_complete p name memberName fields required read budget s index Lookup Calls Size Slot)].
 intros c initial result Run;eapply exec_success_more;[|exact Run];pose proof(decl_fuel_bound(heap s)index budget);lia.
Qed.
End AguaLFrontDeclUniform.
Print Assumptions AguaLFrontDeclUniform.decl_uniform.
