(** A computed child endpoint and its proved source scanner bounds discharge
    the actual EndReader slot contract, including zero and progress guards. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclEndpoints
 AguaLFrontSourceDeclReadout AguaLFrontSourceRecordReaders AguaLFrontSourceObjectListState AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclEndpoints
 AguaLFrontSourceDeclReadout AguaLFrontSourceRecordReaders AguaLFrontSourceObjectListState AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceEndpointSlot.
Theorem endpoint_slot_source State A name endpoint m bit scan(put:A->State->State):
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->ObjectReaderSource A m(endpoint name)scan->
 forall position start state,(position<start<=List.length(frontInput m))%nat->
 DeclReaderSource(EndReader name)(endpointDeclRead endpoint(EndReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(read(slotOf bit scan put)(frontInput m)start state))/\
 (readerEnd(read(slotOf bit scan put)(frontInput m)start state)<=List.length(frontInput m))%nat.
Proof.
 intros Size Reader position start state Bounds;rewrite slot_endpoint.
 destruct(Reader start ltac:(lia))as[Value Bound];split;[|exact Bound].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 apply endpoint_reader_source;[exact I|lia|lia|exact Value].
Qed.
End AguaLFrontSourceEndpointSlot.
Print Assumptions AguaLFrontSourceEndpointSlot.endpoint_slot_source.
