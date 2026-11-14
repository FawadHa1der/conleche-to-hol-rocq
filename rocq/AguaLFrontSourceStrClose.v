(** Exact source result of the actual str_close function, retaining the
    real lookup, invocation, and physical input-length premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontStrCloseCode
  AguaLFrontStrCloseExecution AguaLFrontSourceCloseModel ScanCursorStringEnd.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontStrCloseCode
  AguaLFrontStrCloseExecution AguaLFrontSourceCloseModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStrClose.
Theorem str_close_source_invoke p fuel name s index values final :
  lookup p name=Some(exactStrClose stringCloseClasses) ->
  Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
  invoke p(exec p fuel)name[index]s=Ok(values,final) ->
  values=[W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput(heap s))(Z.to_nat(U index))))] /\ final=s.
Proof.
  intros Lookup Size Run;destruct(str_close_invoke p fuel stringCloseClasses name s index values final Lookup Run)
    as[value[Values[Final Model]]].
  rewrite(str_close_source_model fuel(heap s)index value Size Model)in Values;auto.
Qed.
Print Assumptions str_close_source_invoke.
End AguaLFrontSourceStrClose.
