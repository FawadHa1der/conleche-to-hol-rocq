(** Full finite execution of the actual optimized while loop.  Its
    ordinary call semantics are discharged by the proved helper contracts. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor
  AguaLFrontEscapeTail AguaLFrontEscapeIteration.
Import ListNotations X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor
  AguaLFrontEscapeTail AguaLFrontEscapeIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeLoop.
Local Opaque word byte U W escapeRunCode escapeTailCode escapeStepModel.
Theorem escape_loop_exec p classes escapeName utf8Name :
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  forall fuel s signal final,
  exec p fuel (escapeLoopCode classes escapeName utf8Name) s=Ok(signal,final) ->
  signal=Normal /\
  escapeLoopModel fuel (heap s) classes (locals s 2) (locals s 9) (locals s 10) (locals s 1) (locals s 4) (locals s 3)=
    Some(locals final 3,heap final) /\ EscapeParameters s final.
Proof.
  intros Read Write fuel;induction fuel as [|fuel IH];intros s signal final Run;[discriminate|].
  rewrite escape_loop_code_parts in Run.
  remember(Seq(escapeRunCode classes)(escapeTailCode escapeName utf8Name)) as iteration eqn:Code in Run.
  cbn [exec step evalC evalE evalCmp bind] in Run.
  cbn [escapeLoopModel];destruct(U(locals s 4) <? U(locals s 1)) eqn:Go;cbn [bind] in Run.
  - destruct(step p (exec p fuel) iteration s)
      as [[r middle]|error] eqn:Iteration;cbn [bind] in Run;[|discriminate].
    rewrite Code in Iteration.
    destruct(escape_iteration p fuel classes escapeName utf8Name s r middle Read Write Iteration)
      as [Normal [cursor [Model [State KeepParams]]]];subst r;cbn [bind] in Run.
    rewrite Code,<-escape_loop_code_parts in Run.
    destruct(IH middle signal final Run) as [Normal [After FinalParameters]].
    rewrite Model;cbn [escapeIndex escapeCount escapeMemory].
    destruct State as [Memory [Index Count]].
    rewrite Memory,Index,Count in After.
    rewrite (KeepParams 1%nat ltac:(auto)),(KeepParams 2%nat ltac:(auto)),
      (KeepParams 9%nat ltac:(auto)),(KeepParams 10%nat ltac:(auto)) in After.
    split;[exact Normal|split;[exact After|]].
    intros n Param;rewrite(FinalParameters n Param);apply KeepParams;exact Param.
  - injection Run as Normal Output;subst signal final;split;[reflexivity|split;[reflexivity|]].
    intros n Param;reflexivity.
Qed.
Print Assumptions escape_loop_exec.
End AguaLFrontEscapeLoop.
