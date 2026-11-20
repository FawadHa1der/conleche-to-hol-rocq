(** Exact CLI dispatch and printing before checkMain. Hardware concurrency
    is the external pure runtime value used by getD's default. The checker
    callback retains file, mode, progress, worker count and marking flag. *)
From Stdlib Require Import Lists.List Strings.String micromega.Lia.
From ConLeche Require Import Syntax SourceCliArgs SourceCliUsage SourceOutputIO
 SourceIOEffects SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceCliDispatchIO.
Module A:=SourceCliArgs.
Definition CheckMain:=Text->CheckMode->nat->nat->bool->Program nat.
Definition body(checkMain:CheckMain)argv hardware:Program nat:=match A.dispatch argv hardware with
 |A.Help=>SourceOutputIO.result false SourceCliUsage.line 0
 |A.Bad message=>bind(SourceOutputIO.stderr(A.lit("con-leche: "%string)++message++[10]))
  (fun _=>SourceOutputIO.result true SourceCliUsage.line 3)
 |A.Usage=>SourceOutputIO.result true SourceCliUsage.line 3
 |A.Check file mode stride jobs mark=>checkMain file mode stride jobs mark end.
Theorem zero checkMain argv hardware events:
 Runs(body checkMain argv hardware)events(Normal 0)->
 A.dispatch argv hardware=A.Help \/ exists file mode stride jobs mark,
 A.dispatch argv hardware=A.Check file mode stride jobs mark /\
 Runs(checkMain file mode stride jobs mark)events(Normal 0).
Proof.
 unfold body;destruct(A.dispatch argv hardware)as[|message| |file mode stride jobs mark]eqn:Dispatch;intro Run.
 - left;reflexivity.
 - destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[u[a[b[E[Message Usage]]]]].
   pose proof(SourceOutputIO.result_normal true SourceCliUsage.line 3 b 0 Usage);discriminate.
 - pose proof(SourceOutputIO.result_normal true SourceCliUsage.line 3 events 0 Run);discriminate.
 - right;exists file,mode,stride,jobs,mark;split;[reflexivity|exact Run].
Qed.
Theorem code_range checkMain argv hardware:
 (forall file mode stride jobs mark events code,Runs(checkMain file mode stride jobs mark)events(Normal code)->code<4)->
 forall events code,Runs(body checkMain argv hardware)events(Normal code)->code<4.
Proof.
 intros Bounded events code;unfold body;destruct(A.dispatch argv hardware)as[|message| |file mode stride jobs mark];intro Run.
 - rewrite(SourceOutputIO.result_normal false SourceCliUsage.line 0 events code Run);lia.
 - destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[u[a[b[E[Message Usage]]]]].
   rewrite(SourceOutputIO.result_normal true SourceCliUsage.line 3 b code Usage);lia.
 - rewrite(SourceOutputIO.result_normal true SourceCliUsage.line 3 events code Run);lia.
 - eapply Bounded;exact Run.
Qed.
Theorem no_exit checkMain argv hardware:
 (forall file mode stride jobs mark,NoExit(checkMain file mode stride jobs mark))->NoExit(body checkMain argv hardware).
Proof.
 intro Good;unfold body;destruct(A.dispatch argv hardware)as[|message| |file mode stride jobs mark].
 - apply SourceOutputIO.result_no_exit.
 - apply no_exit_bind;[apply SourceOutputIO.stderr_no_exit|intro;apply SourceOutputIO.result_no_exit].
 - apply SourceOutputIO.result_no_exit.
 - apply Good.
Qed.
End SourceCliDispatchIO.
Print Assumptions SourceCliDispatchIO.zero.
Print Assumptions SourceCliDispatchIO.code_range.
