(** The actual hexadecimal-digit classifier, including its explicit
    rejected result and unchanged state, over arbitrary 64-bit input words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexValue.
Definition frontHexRange lo hi := CAnd (Compare Ule (Const(W lo)) (Var 0)) (Compare Ule (Var 0) (Const(W hi))).
Definition frontHexValueBody :=
  Seq (Ite (frontHexRange 48 57) (Return[Const(W 1);Binary BSub (Var 0) (Const(W 48))]) Skip)
  (Seq (Ite (frontHexRange 97 102) (Return[Const(W 1);Binary BSub (Var 0) (Const(W 87))]) Skip)
  (Seq (Ite (frontHexRange 65 70) (Return[Const(W 1);Binary BSub (Var 0) (Const(W 55))]) Skip)
  (Return[Const(W 0);Const(W 0)]))).
Definition exactFrontHexValue := FunDecl 1 1 frontHexValueBody.
Definition frontHexNibble cp :=
  if (U(W 48) <=? U cp) && (U cp <=? U(W 57)) then Some(sub cp (W 48))
  else if (U(W 97) <=? U cp) && (U cp <=? U(W 102)) then Some(sub cp (W 87))
  else if (U(W 65) <=? U cp) && (U cp <=? U(W 70)) then Some(sub cp (W 55))
  else None.
Definition frontHexResult (value:option word) := match value with
  | Some v=>[W 1;v] | None=>[W 0;W 0] end.
Local Opaque U W sub.
Theorem front_hex_value_body p k s :
  step p k frontHexValueBody s=Ok(Returned(frontHexResult(frontHexNibble(locals s 0))),s).
Proof.
  unfold frontHexResult,frontHexNibble.
  cbn [frontHexValueBody frontHexRange step evalC evalE evalArgs evalCmp evalBin bind frontHexNibble].
  repeat match goal with |- context[?a <=? ?b] => destruct (a <=? b);cbn [bind] end;reflexivity.
Qed.
Theorem front_hex_value_invoke p fuel name s cp values final :
  lookup p name=Some exactFrontHexValue ->
  invoke p (exec p fuel) name [cp] s=Ok(values,final) ->
  values=frontHexResult(frontHexNibble cp) /\ final=s.
Proof.
  intros Lookup Run;apply invoke_body with(fd:=exactFrontHexValue) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) frontHexValueBody (State(heap s)(localsInit[cp]))=Ok(signal,last)) in Body.
  rewrite front_hex_value_body in Body;injection Body as Signal Last;subst signal last.
  split;[exact Values|destruct s;exact Final].
Qed.
Print Assumptions front_hex_value_invoke.
End AguaLFrontHexValue.
