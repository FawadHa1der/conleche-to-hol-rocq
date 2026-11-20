(** Total endpoint bounds for direct source container parsers, including
    rejection zero and mapped source payload records. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorList
 AguaLFrontSourceSubEnd AguaLFrontSourceContainerBounds.
Import ScanTypes ScanCursorResult AguaLFrontSourceSubEnd AguaLFrontSourceContainerBounds.
Unset Implicit Arguments.
Module AguaLFrontSourceContainerEndpoints.
Theorem object_endpoint_bound State(fields:Key->option(ScanCursorObject.Slot State))required initial b i:
 readerEnd(ScanCursorObject.scanObject fields required initial b i)<=List.length b.
Proof.
 destruct(ScanCursorObject.scanObject fields required initial b i)as[value endpoint|tag error]eqn:Read;cbn[readerEnd];[|lia].
 exact(proj2(object_success_bounds State fields required initial b i value endpoint Read)).
Qed.
Theorem list_endpoint_bound A start(reader:Bytes->nat->Result A)b i:
 readerEnd(ScanCursorList.scanList start reader b i)<=List.length b.
Proof.
 destruct(ScanCursorList.scanList start reader b i)as[value endpoint|tag error]eqn:Read;cbn[readerEnd];[|lia].
 exact(proj2(list_success_bounds A start reader b i value endpoint Read)).
Qed.
End AguaLFrontSourceContainerEndpoints.
Print Assumptions AguaLFrontSourceContainerEndpoints.object_endpoint_bound.
