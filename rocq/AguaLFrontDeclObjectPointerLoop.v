(** Complete original declaration-object loop and invocation preserve a
    source-parsed parameter pointer, without supplied member observations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontDeclObjectPayloadCode
 AguaLFrontDeclPointerState AguaLFrontDeclObjectPointer AguaLFrontSourceConstantPayload.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontDeclObjectPayloadCode
 AguaLFrontDeclPointerState AguaLFrontDeclObjectPointer AguaLFrontSourceConstantPayload.
Unset Implicit Arguments.
Module AguaLFrontDeclObjectPointerLoop.
Local Opaque word byte U W eqb declObjectPayloadIteration.
Theorem decl_object_loop_pointer calls p fuel s signal final:
 DeclPayloadLookups calls p->(Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 DeclPointerState(heap s)(locals s 3%nat)->
 exec p fuel declObjectPayloadLoop s=Ok(signal,final)->
 heap final=heap s /\exists values,signal=Returned values /\DeclPointerState(heap final)(nth 2 values(W 0)).
Proof.
 intro Lookups;revert s signal final;induction fuel as[|fuel IH];intros s signal final Size Initial Run;[discriminate|].
 cbn[exec declObjectPayloadLoop step evalC evalCmp evalE bind]in Run.
 change(eqb(W 0)(W 0))with true in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)declObjectPayloadIteration s)as[[q mid]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
 destruct(decl_object_iteration_pointer calls p fuel s q mid Lookups Size Initial Iteration)as[Heap Pointer].
 destruct q.
 - destruct(IH mid signal final ltac:(rewrite Heap;exact Size)Pointer Run)as[Final[values[Signal Result]]].
   split;[rewrite Final;exact Heap|exists values;auto].
 - contradiction.
 - injection Run as Signal Final;subst signal final;split;[exact Heap|exists l;split;[reflexivity|exact Pointer]].
Qed.
Local Opaque declObjectPayloadLoop.
Theorem decl_object_pointer calls p fuel name s start values final:
 DeclPayloadLookups calls p->lookup p name=Some exactDeclObjectPayload->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke p(exec p fuel)name[start]s=Ok(values,final)->
 final=s /\DeclPointerState(heap final)(nth 2 values(W 0)).
Proof.
 intros Lookups Lookup Size Run;apply invoke_body with(fd:=exactDeclObjectPayload)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 cbn[exec exactDeclObjectPayload body declObjectPayloadBody step evalE evalArgs bind locals localsInit nth]in Body.
 match type of Body with
 |context[step ?program ?interpreter declObjectPayloadLoop ?ready]=>
  destruct(step program interpreter declObjectPayloadLoop ready)as[[r mid]|error]eqn:Loop;cbn[bind]in Body;[|discriminate];
  destruct(decl_object_loop_pointer calls p(Datatypes.S fuel)ready r mid Lookups Size ltac:(left;reflexivity)Loop)
  as[Heap[vs[Signal Pointer]]]
 end.
 subst r;injection Body as Signal Last;subst signal last;cbn[retVal]in Values;subst values final.
 split;[rewrite Heap;destruct s;reflexivity|exact Pointer].
Qed.
Theorem decl_object_nonzero_pointer calls p fuel name s start values final:
 DeclPayloadLookups calls p->lookup p name=Some exactDeclObjectPayload->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke p(exec p fuel)name[start]s=Ok(values,final)->nth 2 values(W 0)<>W 0->
 exists ids,ListPointer(heap final)(nth 2 values(W 0))ids.
Proof.
 intros Lookups Lookup Size Run Nonzero.
 destruct(decl_object_pointer calls p fuel name s start values final Lookups Lookup Size Run)as[Final[Zero|Pointer]];
 [contradiction|exact Pointer].
Qed.
End AguaLFrontDeclObjectPointerLoop.
Print Assumptions AguaLFrontDeclObjectPointerLoop.decl_object_nonzero_pointer.
