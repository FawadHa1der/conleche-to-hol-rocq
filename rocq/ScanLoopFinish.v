(** The existing scanner loop commutes with a final record constructor.
    Continue states and progress guards are preserved exactly. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes Scan.
Import ScanTypes.
Unset Implicit Arguments.
Module ScanLoopFinish.
Definition step{State A B}(finish:A->B)(read:Bytes->State->Scan.LoopStep State A)
 (input:Bytes)(state:State):Scan.LoopStep State B:=
 match read input state with
 |Scan.Finished result=>Scan.Finished(resultMap finish result)
 |Scan.Continue rest next=>Scan.Continue rest next end.
Theorem evaluation:forall State A B(finish:A->B)read input state result,
 Scan.LoopEval read input state result->
 @Scan.LoopEval State B(step finish read)input state(resultMap finish result).
Proof.
 intros State A B finish read input state result run;induction run.
 - apply Scan.eval_done;unfold step;rewrite H;reflexivity.
 - eapply Scan.eval_next;[unfold step;rewrite H;reflexivity|exact H0|exact IHrun].
 - eapply Scan.eval_stalled;[unfold step;rewrite H;reflexivity|exact H0].
Qed.
Theorem run:forall State A B(finish:A->B)read input state,
 @Scan.run State B(step finish read)input state=resultMap finish(Scan.run read input state).
Proof. intros;apply Scan.run_complete;apply evaluation;apply Scan.run_correct. Qed.
End ScanLoopFinish.
Print Assumptions ScanLoopFinish.run.
