(** Exact dispatch execution with arbitrary caller state and word arguments;
    neither child invocations nor a successful-result oracle is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveSlotCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveSlotCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveSlotExecution.
Local Opaque U W word byte.
Theorem ind_slot_step p k s:
 step p k indSlotBody s=Ok(Returned(indSlotValues(locals s 0)(locals s 1)),s).
Proof.
 unfold indSlotBody,indSlotValues;cbn[step evalC evalE evalCmp evalArgs bind];unfold X64Words.eqb.
 change(U(W 0))with 0;change(U(W 1))with 1;change(U(W 2))with 2;change(U(W 3))with 3;
 change(U(W 8))with 8;change(U(W 10))with 10;change(U(W 11))with 11;change(U(W 22))with 22;
 change(U(W 24))with 24;change(U(W 25))with 25;change(U(W 26))with 26;change(U(W 27))with 27;
 change(U(W 31))with 31;change(U(W 34))with 34;change(U(W 36))with 36;change(U(W 39))with 39;
 change(U(W 40))with 40;change(U(W 41))with 41;change(U(W 42))with 42;change(U(W 43))with 43;
 change(U(W 44))with 44;change(U(W 50))with 50;change(U(W 52))with 52;change(U(W 53))with 53;
 change(U(W 61))with 61;change(U(W 63))with 63.
 repeat match goal with |-context[if ?test then _ else _]=>destruct test eqn:?;cbn[bind orb andb negb evalE evalArgs];try discriminate end;congruence.
Qed.
Theorem ind_slot_invoke p fuel name s kind key:
 lookup p name=Some exactIndSlot->
 invoke p(exec p(Datatypes.S fuel))name[kind;key]s=Ok(indSlotValues kind key,s).
Proof.
 intro Lookup;unfold invoke;rewrite Lookup;cbn[exactIndSlot body exec];rewrite ind_slot_step.
 cbn[locals localsInit nth bind retVal heap];destruct s;reflexivity.
Qed.
End AguaLFrontInductiveSlotExecution.
Print Assumptions AguaLFrontInductiveSlotExecution.ind_slot_invoke.
