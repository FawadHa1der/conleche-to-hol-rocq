(** One complete optimized loop iteration: actual scan/copy, decoder call,
    UTF-8 write call, and progress checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeRun
  AguaLFrontEscapeCursor AguaLFrontEscapeTail.
Import ListNotations X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeRun
  AguaLFrontEscapeCursor AguaLFrontEscapeTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeIteration.
Definition EscapeParameters before after := forall n,
  n=1%nat \/ n=2%nat \/ n=9%nat \/ n=10%nat -> locals after n=locals before n.
Local Opaque word byte U W escapeRunCode escapeTailCode.
Theorem escape_iteration p fuel classes escapeName utf8Name s signal final :
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  step p (exec p fuel) (Seq(escapeRunCode classes)(escapeTailCode escapeName utf8Name)) s=Ok(signal,final) ->
  signal=Normal /\ exists cursor,
    escapeStepModel (heap s) classes (locals s 2) (locals s 9) (locals s 10) (locals s 1) (locals s 4) (locals s 3)=Some cursor /\
    EscapeCursorState cursor final /\ EscapeParameters s final.
Proof.
  intros Read Write Run;cbn [step] in Run.
  destruct(step p (exec p fuel) (escapeRunCode classes) s) as [[r middle]|error] eqn:Plain;
    cbn [bind] in Run;[|discriminate].
  destruct(escape_run_body p (exec p fuel) classes s r middle Plain)
    as [Normal [Memory [Index [Count [Bounds Frame]]]]];subst r;cbn [bind] in Run.
  destruct(escape_tail_body p fuel escapeName utf8Name middle signal final Read Write Run)
    as [Normal [cursor [Model [State TailFrame]]]].
  assert(Ending:locals middle 1=locals s 1) by (apply Frame;lia).
  assert(Top:locals middle 2=locals s 2) by (apply Frame;lia).
  split;[exact Normal|exists cursor;split].
  - unfold escapeStepModel;rewrite Memory,Index,Count,Ending,Top in Model;exact Model.
  - split;[exact State|].
    intros n Param;rewrite TailFrame by lia;apply Frame;lia.
Qed.
Print Assumptions escape_iteration.
End AguaLFrontEscapeIteration.
