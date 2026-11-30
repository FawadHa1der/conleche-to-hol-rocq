(** The value returned by result?.get/getD is stable after resolution,
    including dropped promises and later competing cleanup resolutions.
    An unresolved promise has no returned value. *)
From ConLeche Require Import SourcePromiseProtocol SourcePromiseSlots.
Unset Implicit Arguments.
Module SourcePromiseReadHistory.
Module P:=SourcePromiseProtocol.
Module S:=SourcePromiseSlots.
Section Payload.
Context(A:Type)(default:A).
Theorem resolved s value:S.read A default s=Some value->exists stored,
 P.stored A s=Some stored /\ value=match stored with Some x=>x|None=>default end.
Proof.
 unfold S.read;destruct(P.stored A s)as[[x|]|]eqn:At;intro Read;try discriminate;
 injection Read as Equal;subst value;[exists(Some x)|exists None];split;reflexivity.
Qed.
Theorem pending s:P.stored A s=None->S.read A default s=None.
Proof. intro Empty;unfold S.read;rewrite Empty;reflexivity. Qed.
Theorem retained s out value:P.Runs A s out->P.Good A s->S.read A default s=Some value->
 S.read A default out=Some value.
Proof.
 intros Run Good Read;destruct(resolved s value Read)as[stored[At Equal]];subst value.
 pose proof(proj2(P.first_wins A s out Run Good)stored At)as After.
 unfold S.read;rewrite After;destruct stored;reflexivity.
Qed.
End Payload.
End SourcePromiseReadHistory.
Print Assumptions SourcePromiseReadHistory.retained.
