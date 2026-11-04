(** Finite execution of the exact While compiler for recursively verified
    data bodies. R14=n corresponds to source fuel S n: successful backedges
    decrement the real counter, and the zero-counter path reaches the real
    ca_exhausted label. No machine-body or loop-execution premise remains. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.Wf_nat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64BranchHoare X64ExitHoare X64WhileHoare X64WhileRecursion
  AguaL AguaLBce AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLIfCommand AguaLWhileCommand
  AguaLCompilerWF AguaLCompilerFuel AguaLFuelCommand AguaLMemoryState AguaLMemoryContext AguaLReservedFrameRegisters AguaLSteadyRegisters
  AguaLMemoryFuel AguaLDataStatements AguaLDataWhileSource AguaLMemoryLoopContext AguaLLoopRegisters AguaLDataLoopBody AguaLMemoryLoopCondition.
Import ListNotations X64Words X64 X64Hoare X64BranchHoare X64ExitHoare X64WhileHoare X64WhileRecursion
  AguaLBce AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLIfCommand AguaLWhileCommand
  AguaLCompilerWF AguaLCompilerFuel AguaLFuelCommand AguaLMemoryState AguaLMemoryContext AguaLReservedFrameRegisters AguaLSteadyRegisters
  AguaLMemoryFuel AguaLDataStatements AguaLDataWhileSource AguaLMemoryLoopContext AguaLLoopRegisters AguaLDataLoopBody AguaLMemoryLoopCondition.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLDataWhile.
Definition loopErrorLabel err := match err with AguaL.OutOfFuel=>"ca_exhausted"%string|_=>"ca_error"%string end.
Definition LoopRefines c t path p w budget condition body n l d :=
  match AguaL.exec p (Datatypes.S n) (AguaL.While condition body) l with
  | AguaL.Ok (signal,last)=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.While condition body)) (fun u=>u=d)
        (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.While condition body))) t w last u budget /\ LoopFrame d u)
  | AguaL.Error err=>(err=AguaL.OutOfBounds \/ err=AguaL.OutOfFuel) /\
      Exits (compileS c path (AguaL.While condition body)) (loopErrorLabel err) (fun u=>u=d)
  end.
Theorem data_while_head_refines c t path p w budget condition body : DataStatement body -> ControlAllocation c ->
  condWF (localsCount c) t condition=true -> stmtWF p (localsCount c) t body=true ->
  (tempsC condition<=budget)%nat -> (tempsS (allocation c) (resultCount c) body<=budget)%nat ->
  forall n l d,MemoryState (loopHeadContext c body) t w l d budget -> U (regs d R14)=Z.of_nat n ->
    LoopRefines c t path p w budget condition body n l d.
Proof.
  intros Data Control CW BW CB BB n; induction n as [n IH] using lt_wf_ind; intros l d Head Counter.
  unfold LoopRefines; rewrite (@data_while_unroll p n condition body l Data).
  pose proof (@memory_loop_condition c t path w l d budget condition body Head CW CB) as Cond.
  destruct (AguaL.evalC condition l) as [[]|err] eqn:Eval; cbn [AguaL.bind].
  - pose proof (@data_statement_signal p 0 body Data l) as Signal.
    destruct (AguaL.step p (AguaL.exec p 0) body l) as [[signal mid]|err] eqn:Step; cbn [AguaL.bind snd].
    + subst signal.
      assert (Body:Triple (loopBody c path condition body)
        (fun u=>MemoryState (branchContext (loopHeadContext c body) condition true) t w l u budget /\ Steady c d u)
        (fun u=>MemoryState (loopHeadContext c body) t w mid u budget /\ Steady c d u)).
      { intros prog host k entry K Code [Branch Before] Next.
        pose proof (@data_loop_body c t path p w l d entry budget condition body Data Head Branch BW BB) as Correct.
        rewrite Step in Correct; eapply (proj2 Correct); [exact Code|reflexivity|].
        intros out [Memory After]; apply Next; split; [exact Memory|eapply steady_trans with (c':=c); [reflexivity|exact Before|exact After]]. }
      destruct n as [|n].
      * cbn [AguaL.exec loopErrorLabel]; split; [right; reflexivity|].
        rewrite compile_while_layout; eapply while_fuel_exit; [exact Cond|exact Body|].
        intros prog host k entry K Code [_ Before] Next.
        eapply burnFuel_zero; [rewrite (stable_fuel (steady_control Before Control)); exact Counter|exact Code|reflexivity|exact Next].
      * assert (Fuel:Triple AguaLCompileValues.burnFuel
          (fun u=>MemoryState (loopHeadContext c body) t w mid u budget /\ Steady c d u)
          (fun u=>MemoryState (loopHeadContext c body) t w mid u budget /\ LoopFrame d u /\ U (regs u R14)=Z.of_nat n)).
        { intros prog host k entry K Code [Memory Before] Next.
          pose proof (steady_control Before Control) as Reserved.
          assert (Positive:0<U (regs entry R14)) by (rewrite (stable_fuel Reserved),Counter; lia).
          eapply burnFuel_positive; [exact Positive|exact Code|reflexivity|]; intros out Eq; subst out; apply Next; split.
          - apply memory_burned; [eapply control_allocation_context with (c:=c); [reflexivity|exact Control]|exact Memory].
          - split; [eapply loop_frame_trans; [eapply steady_loop_frame; [exact Control|exact Before]|apply burned_loop_frame,Positive]|].
            rewrite burned_positive_value by exact Positive; rewrite (stable_fuel Reserved),Counter,Nat2Z.inj_succ; lia. }
        pose proof (@data_while_outcome p (Datatypes.S n) condition body Data mid) as Source.
        destruct (AguaL.exec p (Datatypes.S n) (AguaL.While condition body) mid) as [[signal last]|err] eqn:Tail.
        -- change (signal=AguaL.Normal) in Source; subst signal; split; [reflexivity|]; rewrite compile_while_layout.
           eapply while_repeat_triple; [exact Cond|exact Body|exact Fuel|].
           intros entry [Memory [Before Remaining]].
           pose proof (IH n ltac:(lia) mid entry Memory Remaining) as Rest; unfold LoopRefines in Rest; rewrite Tail in Rest.
           destruct Rest as [_ Rest]; rewrite compile_while_layout in Rest.
           eapply triple_weaken; [intros u Eq; exact Eq| |exact Rest].
           intros out [Result After]; split; [exact Result|eapply loop_frame_trans; eauto].
        -- split; [exact Source|]; rewrite compile_while_layout; unfold Exits.
           eapply while_repeat_branch; [exact Cond|exact Body|exact Fuel|].
           intros entry [Memory [Before Remaining]].
           pose proof (IH n ltac:(lia) mid entry Memory Remaining) as Rest; unfold LoopRefines in Rest; rewrite Tail in Rest.
           rewrite compile_while_layout in Rest; exact (proj2 Rest).
    + subst err; cbn [loopErrorLabel]; split; [left; reflexivity|].
      rewrite compile_while_layout; unfold Exits; eapply while_body_exit; [exact Cond|].
      intros prog host k entry K Code [Branch Before] Next.
      pose proof (@data_loop_body c t path p w l d entry budget condition body Data Head Branch BW BB) as Correct.
      rewrite Step in Correct; eapply (proj2 Correct); [exact Code|reflexivity|exact Next].
  - split; [reflexivity|]; rewrite compile_while_layout.
    eapply triple_weaken; [intros u Eq; exact Eq| |apply while_false; exact Cond].
    intros out [Memory Before]; split; [eapply memory_loop_exit; [exact Data|exact Memory]|eapply steady_loop_frame; eauto].
  - destruct Cond as [Err Exit]; subst err; cbn [loopErrorLabel]; split; [left; reflexivity|].
    rewrite compile_while_layout; apply while_condition_exit,Exit.
Qed.
Theorem data_while_refines c t path p w budget condition body n l d : DataStatement body -> ControlAllocation c ->
  MemoryState c t w l d budget -> stmtWF p (localsCount c) t (AguaL.While condition body)=true ->
  (tempsS (allocation c) (resultCount c) (AguaL.While condition body)<=budget)%nat -> U (regs d R14)=Z.of_nat n ->
  LoopRefines c t path p w budget condition body n l d.
Proof.
  intros Data Control State WF Bound Counter; cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [CW BW].
  cbn [tempsS] in Bound; eapply data_while_head_refines; [exact Data|exact Control|exact CW|exact BW|lia|lia|apply memory_head,State|exact Counter].
Qed.
Print Assumptions data_while_head_refines.
Print Assumptions data_while_refines.
End AguaLDataWhile.
