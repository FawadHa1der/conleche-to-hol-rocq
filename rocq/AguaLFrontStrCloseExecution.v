(** Complete actual str_close invocation, including loop termination and
    the zero returned when no closing quote is reached. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontStrCloseCode AguaLFrontStrCloseLoop.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontStrCloseCode AguaLFrontStrCloseLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseExecution.
Local Opaque word byte U W strCloseLoop strCloseModel.
Theorem str_close_body p fuel classes s signal final :
  step p(exec p fuel)(strCloseBody classes)s=Ok(signal,final) ->
  exists value,signal=Returned[value] /\ heap final=heap s /\
    strCloseModel(Datatypes.S fuel)(heap s)classes(locals s 0)=Some value.
Proof.
  intro Run;unfold strCloseBody in Run;cbn[step]in Run.
  destruct(step p(exec p fuel)(strCloseLoop classes)s)as[[r mid]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
  assert(LoopExec:exec p(Datatypes.S fuel)(strCloseLoop classes)s=Ok(r,mid))by exact Loop.
  destruct(str_close_loop p classes(Datatypes.S fuel)s r mid LoopExec)as[value[Model[Memory[Returned|[Normal Zero]]]]].
  - subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final;exists value;auto.
  - subst r value;cbn[step evalArgs evalE bind]in Run;injection Run as Signal State;subst signal final;exists(W 0);auto.
Qed.
Theorem str_close_invoke p fuel classes name s index values final :
  lookup p name=Some(exactStrClose classes) ->
  invoke p(exec p fuel)name[index]s=Ok(values,final) ->
  exists value,values=[value] /\ final=s /\ strCloseModel fuel(heap s)classes index=Some value.
Proof.
  intros Lookup Run;apply invoke_body with(fd:=exactStrClose classes)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)(strCloseBody classes)(State(heap s)(localsInit[index]))=Ok(signal,last))in Body.
  destruct(str_close_body p fuel classes(State(heap s)(localsInit[index]))signal last Body)as[value[Signal[Memory Model]]].
  subst signal;cbn[retVal]in Values;subst values final;exists value;split;[reflexivity|split;[|exact Model]].
  rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions str_close_invoke.
End AguaLFrontStrCloseExecution.
