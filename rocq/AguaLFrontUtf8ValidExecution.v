(** Complete actual utf8_valid invocation, derived through the real
    decoder calls and finite while execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontUtf8ValidCode
  AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidLoop.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontUtf8ValidCode
  AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidExecution.
Local Opaque word byte U W utf8ValidLoop utf8ValidModel.
Theorem utf8_valid_body p fuel classes name s signal final : Utf8CharContract p name ->
  step p(exec p fuel)(utf8ValidBody classes name)s=Ok(signal,final) ->
  exists value,signal=Returned[value] /\ heap final=heap s /\
    utf8ValidModel(Datatypes.S fuel)(heap s)classes(locals s 0)(locals s 1)=Some value.
Proof.
  intros Char Run;unfold utf8ValidBody in Run;cbn[step]in Run.
  destruct(step p(exec p fuel)(utf8ValidLoop classes name)s)as[[r mid]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
  assert(LoopExec:exec p(Datatypes.S fuel)(utf8ValidLoop classes name)s=Ok(r,mid))by exact Loop.
  destruct(utf8_valid_loop p classes name Char(Datatypes.S fuel)s r mid LoopExec)
    as[value[Model[Memory[End[Returned|[Normal One]]]]]].
  - subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final;exists value;auto.
  - subst r value;cbn[step evalArgs evalE bind]in Run;injection Run as Signal State;subst signal final;exists(W 1);auto.
Qed.
Theorem utf8_valid_invoke p fuel classes name charName s index ending values final :
  lookup p name=Some(exactUtf8Valid classes charName) -> Utf8CharContract p charName ->
  invoke p(exec p fuel)name[index;ending]s=Ok(values,final) ->
  exists value,values=[value] /\ final=s /\ utf8ValidModel fuel(heap s)classes index ending=Some value.
Proof.
  intros Lookup Char Run;apply invoke_body with(fd:=exactUtf8Valid classes charName)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)(utf8ValidBody classes charName)(State(heap s)(localsInit[index;ending]))=Ok(signal,last))in Body.
  destruct(utf8_valid_body p fuel classes charName(State(heap s)(localsInit[index;ending]))signal last Char Body)
    as[value[Signal[Memory Model]]].
  subst signal;cbn[retVal]in Values;subst values final;exists value;split;[reflexivity|split;[|exact Model]].
  rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions utf8_valid_invoke.
End AguaLFrontUtf8ValidExecution.
