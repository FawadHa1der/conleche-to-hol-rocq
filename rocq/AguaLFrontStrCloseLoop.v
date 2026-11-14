(** Full finite execution of the actual optimized closing-quote loop,
    including its early returns and unchanged physical memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseIteration.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseLoop.
Local Opaque word byte U W len8 strCloseIteration strCloseStepModel.
Theorem str_close_loop p classes fuel s signal final :
  exec p fuel(strCloseLoop classes)s=Ok(signal,final) ->
  exists value,strCloseModel fuel(heap s)classes(locals s 0)=Some value /\ heap final=heap s /\
    (signal=Returned[value] \/ (signal=Normal /\ value=W 0)).
Proof.
  revert s signal final;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
  cbn[exec strCloseLoop step evalC evalE evalCmp bind]in Run;cbn[strCloseModel].
  destruct(U(locals s 0)<?U(len8(heap s)243));cbn[bind]in Run.
  - destruct(step p(exec p fuel)(strCloseIteration classes)s)as[[r mid]|error]eqn:Step;cbn[bind]in Run;[|discriminate].
    destruct(str_close_iteration p(exec p fuel)classes s r mid Step)as[Memory Result].
    destruct(strCloseStepModel(heap s)classes(locals s 0))as[value|next]eqn:Model.
    + subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final.
      exists value;split;[reflexivity|split;[exact Memory|auto]].
    + destruct Result as[Normal Index];subst r;cbn[bind]in Run.
      change(exec p fuel(strCloseLoop classes)mid=Ok(signal,final))in Run.
      destruct(IH mid signal final Run)as[value[After[Final Result]]].
      rewrite Memory,Index in After;exists value;split;[exact After|split;[rewrite Final;exact Memory|exact Result]].
  - injection Run as Signal State;subst signal final;exists(W 0);repeat split;auto.
Qed.
Print Assumptions str_close_loop.
End AguaLFrontStrCloseLoop.
