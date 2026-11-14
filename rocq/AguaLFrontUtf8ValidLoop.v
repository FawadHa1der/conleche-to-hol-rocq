(** Full finite execution of the actual UTF8 validation loop, including
    early rejection, the terminating cursor, and the unchanged heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidIteration.
Import ListNotations X64Words AguaL AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidLoop.
Local Opaque word byte U W utf8ValidIteration utf8ValidStepModel.
Theorem utf8_valid_loop p classes name : Utf8CharContract p name -> forall fuel s signal final,
  exec p fuel(utf8ValidLoop classes name)s=Ok(signal,final) ->
  exists value,utf8ValidModel fuel(heap s)classes(locals s 0)(locals s 1)=Some value /\
    heap final=heap s /\ locals final 1=locals s 1 /\
    (signal=Returned[value] \/ (signal=Normal /\ value=W 1)).
Proof.
  intros Char fuel;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
  cbn[exec utf8ValidLoop step evalC evalE evalCmp bind]in Run;cbn[utf8ValidModel].
  destruct(U(locals s 0)<?U(locals s 1));cbn[bind]in Run.
  - destruct(step p(exec p fuel)(utf8ValidIteration classes name)s)as[[r mid]|error]eqn:Step;cbn[bind]in Run;[|discriminate].
    destruct(utf8_valid_iteration p fuel classes name s r mid Char Step)as[Memory[Ending Result]].
    destruct(utf8ValidStepModel(heap s)classes(locals s 0)(locals s 1))as[value|next]eqn:Model.
    + subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final.
      exists value;split;[reflexivity|split;[exact Memory|split;[exact Ending|auto]]].
    + destruct Result as[Normal Index];subst r;cbn[bind]in Run.
      change(exec p fuel(utf8ValidLoop classes name)mid=Ok(signal,final))in Run.
      destruct(IH mid signal final Run)as[value[After[Final[End Result]]]].
      rewrite Memory,Index,Ending in After;exists value;split;[exact After|split;[rewrite Final;exact Memory|]].
      split;[rewrite End;exact Ending|exact Result].
  - injection Run as Signal State;subst signal final;exists(W 1);repeat split;auto.
Qed.
Print Assumptions utf8_valid_loop.
End AguaLFrontUtf8ValidLoop.
