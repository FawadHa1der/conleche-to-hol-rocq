(** Exact bounded input reader used by the escape and hexadecimal decoders.
    A successful read is the physical input byte, or zero beyond its supplied end. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage.
Import ListNotations X64Words AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontByteIn.
Definition frontByteAt m ending index := if U index <? U ending
  then W(UB(getD (B 0) (bytes m 243) (U index))) else W 0.
Definition frontByteInBody := Seq (Ite (Compare Ult (Var 0) (Var 1)) (Return[Ld8 243 (Var 0)]) Skip)
  (Return[Const(W 0)]).
Definition exactFrontByteIn := FunDecl 2 2 frontByteInBody.
Local Opaque U W B UB.
Theorem front_byte_in_body p k s signal final :
  step p k frontByteInBody s=Ok(signal,final) ->
  signal=Returned[frontByteAt (heap s) (locals s 1) (locals s 0)] /\ final=s.
Proof.
  intro Run;cbn [frontByteInBody step evalC evalE evalArgs evalCmp bind] in Run.
  unfold frontByteAt;destruct (U(locals s 0) <? U(locals s 1));cbn [bind] in Run.
  - unfold ld8,mapResult,checked in Run;destruct (getZ (bytes(heap s) 243) (U(locals s 0))) as [value|error] eqn:Read;
      cbn [bind] in Run;[|discriminate].
    unfold getD;rewrite Read;injection Run as Signal Final;split;congruence.
  - injection Run as Signal Final;split;congruence.
Qed.
Theorem front_byte_in_invoke p fuel name s index ending values final :
  lookup p name=Some exactFrontByteIn ->
  invoke p (exec p fuel) name [index;ending] s=Ok(values,final) ->
  values=[frontByteAt (heap s) ending index] /\ final=s.
Proof.
  intros Lookup Run;apply invoke_body with(fd:=exactFrontByteIn) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) frontByteInBody (State(heap s)(localsInit[index;ending]))=Ok(signal,last)) in Body.
  destruct(front_byte_in_body p (exec p fuel) (State(heap s)(localsInit[index;ending])) signal last Body) as [Signal Same].
  subst signal last;split;[exact Values|destruct s;exact Final].
Qed.
Print Assumptions front_byte_in_invoke.
End AguaLFrontByteIn.
