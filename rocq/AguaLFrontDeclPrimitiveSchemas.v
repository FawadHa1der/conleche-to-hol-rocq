(** The five exact schemas that use only primitive readers. Their complete
    validator execution now follows solely from real program definitions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclPrimitive
 AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclPrimitive
 AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPrimitiveSchemas.
Lemma axiom_primitive:PrimitiveFields axiomFields.
Proof. intros f Member;cbn[axiomFields In]in Member;repeat destruct Member as[<-|Member];cbn[declReader boolean naturals slot];auto;contradiction. Qed.
Lemma theorem_primitive:PrimitiveFields thmFields.
Proof. intros f Member;cbn[thmFields In]in Member;repeat destruct Member as[<-|Member];cbn[declReader boolean naturals slot];auto;contradiction. Qed.
Lemma opaque_primitive:PrimitiveFields opaqueFields.
Proof. intros f Member;cbn[opaqueFields In]in Member;repeat destruct Member as[<-|Member];cbn[declReader boolean naturals slot];auto;contradiction. Qed.
Lemma constructor_primitive:PrimitiveFields indCtorFields.
Proof. intros f Member;cbn[indCtorFields In]in Member;repeat destruct Member as[<-|Member];cbn[declReader boolean naturals slot];auto;contradiction. Qed.
Lemma former_primitive:PrimitiveFields indTypeFields.
Proof. intros f Member;cbn[indTypeFields In]in Member;repeat destruct Member as[<-|Member];cbn[declReader boolean naturals slot];auto;contradiction. Qed.
Theorem primitive_decl_complete p name fields required s index:
 PrimitiveDeclProgram p->PrimitiveFields fields->lookup p name=Some(exactDecl "next_member" fields required)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke p(exec p(declInvokeFuel(heap s)index(declPrimitiveBudget(heap s))))name[index]s=
 Ok(declValue primitiveDeclRead fields required(heap s)index,s).
Proof.
 intros Ready Fields Lookup Size;apply(decl_complete p name "next_member" fields required primitiveDeclRead);
 try assumption;[apply primitive_decl_calls;assumption|apply primitive_slot_progress].
Qed.
End AguaLFrontDeclPrimitiveSchemas.
Print Assumptions AguaLFrontDeclPrimitiveSchemas.primitive_decl_complete.
