(** IO.println/eprintln acquire the current stream, then write the already
    newline-terminated source line. They do not flush it themselves. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceProcessEffects SourceIOEffects SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceOutputIO.
Module P:=SourceProcessEffects.
Definition stderr line:=bind(request(UnitOp P.GetStderr))(fun _=>request(UnitOp(P.WriteStderr line))).
Definition stdout line:=bind(request(UnitOp P.GetStdout))(fun _=>request(UnitOp(P.WriteStdout line))).
Definition optional line:=match line with None=>Return tt|Some text=>stderr text end.
Definition result(error:bool)line code:Program nat:=bind(if error then stderr line else stdout line)(fun _=>Return code).
Theorem result_normal error line code events value:
 Runs(result error line code)events(Normal value)->value=code.
Proof. intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[u[a[b[E[Write Done]]]]];inversion Done;reflexivity. Qed.
Theorem stderr_no_exit line:NoExit(stderr line).
Proof. apply no_exit_bind;[apply(no_exit_request UnitKind)|intro;apply(no_exit_request UnitKind)]. Qed.
Theorem stdout_no_exit line:NoExit(stdout line).
Proof. apply no_exit_bind;[apply(no_exit_request UnitKind)|intro;apply(no_exit_request UnitKind)]. Qed.
Theorem optional_no_exit line:NoExit(optional line).
Proof. destruct line;[apply stderr_no_exit|constructor]. Qed.
Theorem result_no_exit error line code:NoExit(result error line code).
Proof. apply no_exit_bind;[destruct error;[apply stderr_no_exit|apply stdout_no_exit]|intro;constructor]. Qed.
End SourceOutputIO.
Print Assumptions SourceOutputIO.result_normal.
