(** Typed request inversion, preserving the exact reply and one event. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceIOEffects SourceIOTraceFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceIORequestFacts.
Theorem normal k(op:Op k)events value:Runs(request op)events(Normal value)->
 events=[Response op(inr value)] /\ success op value.
Proof.
 intro Run;destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]].
 destruct reply as[error|returned];inversion Next;subst;split;[reflexivity|exact Good].
Qed.
Theorem bind_normal_inv A k(op:Op k)(next:Value k->Program A)events result:
 Runs(bind(request op)next)events(Normal result)->
 exists value rest,events=Response op(inr value)::rest /\ success op value /\ Runs(next value)rest(Normal result).
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[value[before[after[Events[First Last]]]]].
 destruct(normal k op before value First)as[Before Good];exists value,after;rewrite Events,Before;split;[reflexivity|split;assumption].
Qed.
Theorem normal_run k(op:Op k)value:success op value->Runs(request op)[Response op(inr value)](Normal value).
Proof. intro Good;constructor;[exact Good|constructor]. Qed.
End SourceIORequestFacts.
Print Assumptions SourceIORequestFacts.bind_normal_inv.
