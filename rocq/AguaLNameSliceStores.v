(** The name-list allocators store their first element at Var target,
    followed by the original explicit positive offsets. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLPinVectorWrites AguaLIndexedPinStores.
Import ListNotations X64Words AguaL AguaLPinVectorWrites.
Unset Implicit Arguments.
Module AguaLNameSliceStores.
Definition stores target indices tail:=match indices with
 |[]=>tail
 |index::rest=>Seq(St64 200(Var target)(Var index))
  (AguaLIndexedPinStores.stores target 1 rest tail)
 end.
Local Opaque U W set64 bound.
Theorem execution p k target indices tail s signal final:
 step p k(stores target indices tail)s=Ok(signal,final)->
 exists after,Writes(locals s target)0(map(locals s)indices)(heap s)after/\
 step p k tail(State after(locals s))=Ok(signal,final).
Proof.
 destruct indices as[|index rest];intro Run.
 - exists(heap s);split;[apply done|destruct s;exact Run].
 - cbn[stores step evalE bind]in Run.
   destruct(bound(locals s target)(words(heap s)(tier0 200)))eqn:Bound;cbn[bind]in Run;[|discriminate].
   destruct(AguaLIndexedPinStores.execution p k target 1 rest tail
    (State(set64(heap s)(tier0 200)(locals s target)(locals s index))(locals s))signal final Run)
    as[after[Written Tail]].
   exists after;split;[cbn[map];apply put;[exact Bound|exact Written]|exact Tail].
Qed.
End AguaLNameSliceStores.
Print Assumptions AguaLNameSliceStores.execution.
