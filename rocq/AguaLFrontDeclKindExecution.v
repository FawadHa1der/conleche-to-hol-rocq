(** Complete execution of the original declaration classifier. No child
    invocation, heap contract, or result assumption is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclKindCode.
Import ListNotations X64Words AguaL AguaLFrontDeclKindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclKindExecution.
Local Opaque U W word byte.
Theorem decl_kind_step p k s:
 step p k declKindBody s=match declKindValues(locals s 0)(locals s 1)(locals s 2)(locals s 3)with
 |Ok values=>Ok(Returned values,s)|Error error=>Error error end.
Proof.
 unfold declKindBody,declKindValues;cbn[step evalC evalE evalCmp evalArgs bind];unfold X64Words.eqb.
 change(U(W 0))with 0;change(U(W 1))with 1;change(U(W 2))with 2;change(U(W 3))with 3;change(U(W 4))with 4;
 change(U(W 5))with 5;change(U(W 20))with 20;change(U(W 21))with 21;change(U(W 22))with 22;change(U(W 23))with 23;
 change(U(W 24))with 24;change(U(W 18446744073709551615))with 18446744073709551615.
 repeat match goal with |-context[if ?test then _ else _]=>destruct test eqn:?;cbn[bind orb andb negb evalE evalArgs]end;reflexivity.
Qed.
Theorem decl_kind_invoke p fuel name s tag hint height flags:
 lookup p name=Some exactDeclKind->
 invoke p(exec p(Datatypes.S fuel))name[tag;hint;height;flags]s=
 match declKindValues tag hint height flags with Ok values=>Ok(values,s)|Error error=>Error error end.
Proof.
 intro Lookup;unfold invoke;rewrite Lookup;cbn[exactDeclKind body exec];rewrite decl_kind_step.
 cbn[locals localsInit nth];destruct(declKindValues tag hint height flags);cbn[bind retVal heap];destruct s;reflexivity.
Qed.
End AguaLFrontDeclKindExecution.
Print Assumptions AguaLFrontDeclKindExecution.decl_kind_invoke.
