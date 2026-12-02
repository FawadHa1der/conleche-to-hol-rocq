(** Exact checked source stores for one selected dependency list. The list
    indexes caller locals; every memory bound is obtained from execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLPinVectorWrites AguaLPinVectorCompose.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPinVectorWrites AguaLPinVectorCompose.
Unset Implicit Arguments.
Module AguaLIndexedPinStores.
Fixpoint stores target offset indices tail:=match indices with
 |[]=>tail
 |index::rest=>Seq(St64 200(Binary BAdd(Var target)(Const(W(Z.of_nat offset))))(Var index))
   (stores target(Datatypes.S offset)rest tail)
 end.
Local Opaque U W add set64 bound.
Theorem execution p k target offset indices tail s signal final:
 step p k(stores target offset indices tail)s=Ok(signal,final)->
 exists after,Writes(locals s target)offset(map(locals s)indices)(heap s)after/\
 step p k tail(State after(locals s))=Ok(signal,final).
Proof.
 revert offset s;induction indices as[|index rest IH];intros offset s Run.
 - exists(heap s);split;[apply done|destruct s;exact Run].
 - cbn[stores step evalE evalBin bind]in Run.
   destruct(bound(add(locals s target)(W(Z.of_nat offset)))(words(heap s)(tier0 200)))eqn:Bound;
    cbn[bind]in Run;[|discriminate].
   destruct(IH(Datatypes.S offset)
    (State(set64(heap s)(tier0 200)(add(locals s target)(W(Z.of_nat offset)))(locals s index))(locals s))Run)
    as[after[Written Tail]].
   exists after;split.
   + cbn[map];apply put;rewrite address_add;[exact Bound|exact Written].
   + exact Tail.
Qed.
End AguaLIndexedPinStores.
Print Assumptions AguaLIndexedPinStores.execution.
