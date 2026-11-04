(** Complete byte/word store execution from actual WF and one shared memory
    invariant. Success restores that same invariant; source failures reach
    the real ca_error branch. No per-store observation/separation premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Hoare X64ExitHoare AguaL AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLEvalStore
  AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLCompiledByteState AguaLCompiledWordState AguaLMemoryState AguaLWriteSeparation.
Import ListNotations X64Hoare X64ExitHoare AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLEvalStore
  AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLCompiledByteState AguaLCompiledWordState AguaLMemoryState AguaLWriteSeparation.
Set Implicit Arguments.
Module AguaLMemoryStores.
Theorem memory_byte_store c t path p fuel w l d budget a i e : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St8 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St8 a i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St8 a i e)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.St8 a i e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St8 a i e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof WF as Parts; cbn [stmtWF] in Parts; rewrite !andb_true_iff in Parts.
  pose proof (@compiled_byte_store c t path p fuel w l d budget a i e (memory_compiler State) WF Bound
    (fun j J=>separated_bytes (memory_separate State) a (proj1 (proj1 Parts)) j J)) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St8 a i e) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Theorem memory_word_store c t path p fuel w l d budget a i e : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St64 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St64 a i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St64 a i e)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.St64 a i e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St64 a i e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof WF as Parts; cbn [stmtWF] in Parts; rewrite !andb_true_iff in Parts.
  pose proof (@compiled_word_store c t path p fuel w l d budget a i e (memory_compiler State) WF Bound
    (fun j J=>separated_words (memory_separate State) a (proj1 (proj1 Parts)) j J)) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St64 a i e) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Print Assumptions memory_byte_store.
Print Assumptions memory_word_store.
End AguaLMemoryStores.
