(** Compose the already executed primitive readers with actual endpoint
    validators such as strings, hints and nested declaration lists. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields
 AguaLFrontDeclIteration AguaLFrontDeclLoop AguaLFrontDeclProgress AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields
 AguaLFrontDeclIteration AguaLFrontDeclLoop AguaLFrontDeclProgress AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclEndpoints.
Definition endpointDeclRead (endpoint:string->mem->word->word) r m position start:=
 match r with EndReader name=>Readout(endpoint name m start)(W 0)(W 0)|_=>primitiveDeclRead r m position start end.
Definition EndpointFields fields names:=forall f,In f fields->
 declReader f=SlotReader "slot_nat" \/declReader f=BoolReader "scan_bool" \/declReader f=ListReader "scan_nat_list" \/
 exists name,declReader f=EndReader name /\ In name names.
Definition EndpointCalls p endpoint names m budget:=forall name fuel s index,
 In name names->(budget<=fuel)%nat->heap s=m->
 invoke p(exec p fuel)name[index]s=Ok([endpoint name m index],s).
Lemma endpoint_slot_progress endpoint fields m:DeclSlotProgress(endpointDeclRead endpoint)fields m.
Proof.
 intros f position start Member Kind Nonzero;pose proof(primitive_slot_progress fields m f position start Member Kind)as Progress.
 destruct(declReader f);try discriminate;exact(Progress Nonzero).
Qed.
Theorem endpoint_decl_reads p endpoint names fields m budget fuel s:
 PrimitiveDeclProgram p->EndpointFields fields names->EndpointCalls p endpoint names m budget->
 Z.of_nat(List.length(bytes m 243))<wordModulus->heap s=m->
 (declPrimitiveBudget m<=fuel)%nat->(budget<=fuel)%nat->
 DeclReads p(exec p fuel)fields(endpointDeclRead endpoint)s.
Proof.
 intros Ready Fields Calls Size Heap PrimitiveEnough EndpointEnough f Member.
 destruct(Fields f Member)as[Reader|[Reader|[Reader|[name[Reader Named]]]]].
 1-3:assert(Single:PrimitiveFields[f])by(intros g[<-|[]];auto);
   pose proof(primitive_decl_reads p[f]fuel s Ready Single ltac:(rewrite Heap;exact Size)
     ltac:(rewrite Heap;exact PrimitiveEnough)f(or_introl eq_refl))as Run;
   rewrite Reader in Run|-*;exact Run.
 rewrite Reader;cbn[declReaderName declReadInputs endpointDeclRead declReadValues readEnd];rewrite Heap.
 apply Calls;assumption.
Qed.
Theorem endpoint_decl_calls p endpoint names fields m budget:
 PrimitiveDeclProgram p->EndpointFields fields names->EndpointCalls p endpoint names m budget->
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 DeclCalls p "next_member" fields(endpointDeclRead endpoint)m(Nat.max(declPrimitiveBudget m)budget).
Proof.
 intros Ready Fields Calls Size fuel s Enough Heap;split.
 - pose proof(primitive_decl_calls p[]m Ready ltac:(intros f[])Size fuel s ltac:(lia)Heap)as[Member Readers];exact Member.
 - apply(endpoint_decl_reads p endpoint names fields m budget fuel(declMemberState s));
   [exact Ready|exact Fields|exact Calls|exact Size|rewrite decl_member_heap;exact Heap|lia|lia].
Qed.
End AguaLFrontDeclEndpoints.
Print Assumptions AguaLFrontDeclEndpoints.endpoint_decl_calls.
