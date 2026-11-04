(** Tiered word, packed half-word and global stores use the same persistent
    memory invariant as local assignments and byte/plain-word stores. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Hoare X64ExitHoare AguaL AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLEvalStore
  AguaLTable AguaLTableFacts AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLCompiledTierState AguaLCompiledPackedState AguaLCompiledGlobalState
  AguaLMemoryState AguaLWriteSeparation.
Import ListNotations X64Hoare X64ExitHoare AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLEvalStore
  AguaLTable AguaLTableFacts AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLCompiledTierState AguaLCompiledPackedState AguaLCompiledGlobalState
  AguaLMemoryState AguaLWriteSeparation.
Set Implicit Arguments.
Module AguaLMemoryTierStores.
Lemma tier32_evaluated_domain t a tier l value : tier32Ok t a tier=true -> AguaL.evalE tier l=AguaL.Ok value -> dom64 t (AguaL.tierA a value)=true.
Proof.
  destruct tier; cbn [tier32Ok]; intros WF Eval; try (apply table_tier_domain,WF).
  cbn [AguaL.evalE] in Eval; inversion Eval; subst value; exact WF.
Qed.
Theorem memory_tier_store c t path p fuel w l d budget a tier i e : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St64T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St64T a tier i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St64T a tier i e)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.St64T a tier i e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St64T a tier i e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof WF as Parts; cbn [stmtWF] in Parts; rewrite !andb_true_iff in Parts.
  destruct Parts as [[[[Dom Simple] T] I] E].
  pose proof (@compiled_tier_store c t path p fuel w l d budget a tier i e (memory_compiler State) WF Bound
    (fun value _ j J=>separated_tiers (memory_separate State) a value (@table_tier_domain t a value Dom) j J)) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St64T a tier i e) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Theorem memory_packed_store c t path p fuel w l d budget a tier i e : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St32T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St32T a tier i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St32T a tier i e)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.St32T a tier i e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St32T a tier i e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof WF as Parts; cbn [stmtWF] in Parts; rewrite !andb_true_iff in Parts.
  destruct Parts as [[[[Dom Simple] T] I] E].
  pose proof (@compiled_packed_store c t path p fuel w l d budget a tier i e (memory_compiler State) WF Bound
    (fun value Eval j J=>separated_packed (memory_separate State) a value (@tier32_evaluated_domain t a tier l value Dom Eval) j J)) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St32T a tier i e) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Theorem memory_global_store c t path p fuel w l d budget g e : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.GSet g e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.GSet g e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.GSet g e)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.GSet g e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.GSet g e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof WF as Parts; cbn [stmtWF] in Parts; apply andb_true_iff in Parts; destruct Parts as [G E]; apply Nat.ltb_lt in G.
  pose proof (@compiled_global_store c t path p fuel w l d budget g e (memory_compiler State) WF Bound (separated_globals (memory_separate State) G)) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.GSet g e) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Print Assumptions memory_tier_store.
Print Assumptions memory_packed_store.
Print Assumptions memory_global_store.
End AguaLMemoryTierStores.
