(** Direct execution of field storage exposes its actual checked write.
    The call has no child functions or supplied invocation witnesses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveFieldPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldPutExecution.
Local Opaque U W word byte add bound set64.
Theorem ind_field_put_invoke p fuel name s kind base offset value:
 lookup p name=Some exactIndFieldPut->
 invoke p(exec p(Datatypes.S fuel))name[kind;base;offset;value]s=
 if bound(add base offset)(words(heap s)(indFieldArray kind))then
 Ok([W 0],State(indFieldMemory(heap s)kind base offset value)(locals s))else Error OutOfBounds.
Proof.
 intro Lookup;unfold invoke;rewrite Lookup.
 cbn[exactIndFieldPut body exec indFieldPutBody step evalC evalE evalCmp evalArgs bind locals localsInit nth heap setLoc setHeap Nat.eqb].
 unfold X64Words.eqb,indFieldMemory,indFieldArray;change(U(W 3))with 3.
 change(evalBin BAdd base offset)with(add base offset).
 destruct(U kind=?3);cbn[bind localsInit nth locals heap retVal].
 all:change(evalBin BAdd base offset)with(add base offset).
 all:repeat match goal with|-context[if ?test then _ else _]=>destruct test;cbn[bind heap locals setHeap retVal]end;reflexivity.
Qed.
End AguaLFrontInductiveFieldPutExecution.
Print Assumptions AguaLFrontInductiveFieldPutExecution.ind_field_put_invoke.
