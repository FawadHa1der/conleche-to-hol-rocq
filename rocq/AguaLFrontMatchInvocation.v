(** A sufficiently fuelled invocation of the exact matcher always returns
    its finite comparison result, preserving the caller's complete state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchCode AguaLFrontMatchExecution
 AguaLFrontMatchTotal AguaLFrontMatchComplete.
Import ListNotations X64Words AguaL AguaLFrontMatchCode AguaLFrontMatchExecution
 AguaLFrontMatchTotal AguaLFrontMatchComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchInvocation.
Local Opaque word byte U W B UB add eqb matchByte matchRom.
Theorem match_invoke_exists p fuel name table s index offset count:
 lookup p name=Some(exactMatch table) ->
 U offset+U count<=Z.of_nat(List.length table) ->
 (Z.to_nat(U count)<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index;offset;count]s=Ok(values,final).
Proof.
 intros Lookup Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(match_loop_complete p(Datatypes.S fuel)table
  (State(heap s)(localsInit[index;offset;count])) Size ltac:(cbn[locals localsInit nth];lia))
 as[q[t Loop]].
 destruct(match_loop p(Datatypes.S fuel)table
  (State(heap s)(localsInit[index;offset;count]))q t Loop)as[Model[Heap Kind]].
 unfold invoke;rewrite Lookup.
 change(exists values final,bind(step p(exec p fuel)
  (Seq(matchLoop table)(Return[Const(W 1)]))(State(heap s)(localsInit[index;offset;count])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 cbn[step];change(step p(exec p fuel)(matchLoop table)(State(heap s)(localsInit[index;offset;count]))=Ok(q,t))in Loop.
 rewrite Loop;destruct Kind as[Kind|Kind];subst q;cbn[bind step evalArgs evalE retVal];eauto.
Qed.
Theorem match_complete p fuel name table s index offset count:
 lookup p name=Some(exactMatch table) ->
 U offset+U count<=Z.of_nat(List.length table) ->
 (Z.to_nat(U count)<fuel)%nat ->
 invoke p(exec p fuel)name[index;offset;count]s=
 Ok([matchValue(heap s)table index offset count(W 0)],s).
Proof.
 intros Lookup Size Enough;destruct(match_invoke_exists p fuel name table s index offset count Lookup Size Enough)
 as[values[final Run]].
 destruct(match_result p fuel name table s index offset count values final Lookup Run)as[Values Final];subst;exact Run.
Qed.
End AguaLFrontMatchInvocation.
Print Assumptions AguaLFrontMatchInvocation.match_complete.
