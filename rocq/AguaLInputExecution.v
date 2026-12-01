(** Fuel induction closes the actual recursive ROM interpreter simulation;
    no per-callee runtime premise remains in the complete-call theorem. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLInputSpecialization AguaLInputView AguaLInputCalls AguaLInputInvoke AguaLInputStep.
Import ListNotations AguaL AguaLInputSpecialization AguaLInputView AguaLInputCalls AguaLInputInvoke AguaLInputStep.
Unset Implicit Arguments.
Module AguaLInputExecution.
Theorem input_execution input data rename names source target fuel:
 InputClosed input data rename names source target->
 InputSound input data rename names(exec source fuel)(exec target fuel).
Proof.
 intro Closed;induction fuel as[|fuel IH].
 - intros command s signal final Safe Run;discriminate.
 - change(InputSound input data rename names(step source(exec source fuel))(step target(exec target fuel))).
   exact(input_step input data rename names source target(exec source fuel)(exec target fuel)Closed IH).
Qed.
Theorem input_call_execution input data rename names source target fuel name args s returned final:
 InputClosed input data rename names source target->In name names->
 invoke target(exec target fuel)(rename name)args s=Ok(returned,final)->
 invoke source(exec source fuel)name args(inputState input data s)=Ok(returned,inputState input data final).
Proof.
 intros Closed Member Run;exact(input_invoke input data rename names source target(exec source fuel)(exec target fuel)name args s returned final
 Closed(input_execution input data rename names source target fuel Closed)Member Run).
Qed.
End AguaLInputExecution.
Print Assumptions AguaLInputExecution.input_call_execution.
