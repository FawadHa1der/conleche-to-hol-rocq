(** Exact definition and quotient-schema dispatch through primitive, string
    and reducibility-hint readers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclEndpoints
 AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclEndpoints
 AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclEndpointSchemas.
Definition textHintNames:=["scan_string";"scan_hints"].
Lemma definition_endpoints:EndpointFields defFields textHintNames.
Proof.
 intros f Member;cbn[defFields In]in Member;repeat destruct Member as[<-|Member];
 cbn[declReader boolean naturals slot endpoint];auto;try contradiction;
 (right;right;right;eexists;split;[reflexivity|cbn[textHintNames In];auto]).
Qed.
Lemma quotient_endpoints:EndpointFields quotFields textHintNames.
Proof.
 intros f Member;cbn[quotFields In]in Member;repeat destruct Member as[<-|Member];
 cbn[declReader boolean naturals slot endpoint];auto;try contradiction;
 (right;right;right;eexists;split;[reflexivity|cbn[textHintNames In];auto]).
Qed.
Theorem endpoint_decl_complete p endpoint names name fields required budget s index:
 PrimitiveDeclProgram p->EndpointFields fields names->
 EndpointCalls p endpoint names(heap s)budget->lookup p name=Some(exactDecl "next_member" fields required)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke p(exec p(declInvokeFuel(heap s)index(Nat.max(declPrimitiveBudget(heap s))budget)))name[index]s=
 Ok(declValue(endpointDeclRead endpoint)fields required(heap s)index,s).
Proof.
 intros Ready Fields Calls Lookup Size;apply(decl_complete p name "next_member" fields required(endpointDeclRead endpoint));
 try assumption;[apply(endpoint_decl_calls p endpoint names);assumption|apply endpoint_slot_progress].
Qed.
End AguaLFrontDeclEndpointSchemas.
Print Assumptions AguaLFrontDeclEndpointSchemas.endpoint_decl_complete.
