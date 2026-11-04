(** Concrete loop entry, body and backedge states use the compiler's exact
    headF/condAll maps and break label. Data bodies have no Break; a false
    condition therefore establishes the exact loop successor context. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import AguaL AguaLBce AguaLCompileContext AguaLIfCommand AguaLWhileCommand AguaLFlowState AguaLCompilerState
  AguaLMemoryState AguaLMemoryContext AguaLDataStatements.
Import AguaLBce AguaLCompileContext AguaLIfCommand AguaLWhileCommand AguaLFlowState AguaLCompilerState
  AguaLMemoryState AguaLMemoryContext AguaLDataStatements.
Set Implicit Arguments.
Module AguaLMemoryLoopContext.
Lemma data_no_break body : DataStatement body -> hasBrk body=false.
Proof. intro Data; induction Data; cbn [hasBrk]; try reflexivity; rewrite IHData1,IHData2; reflexivity. Qed.
Lemma loop_false_facts fa condition body : hasBrk body=false ->
  postF fa (AguaL.While condition body)=option_map (fun f=>condAll f condition false) (headF fa body).
Proof. intro NoBreak; destruct fa; cbn [postF headF option_map]; [rewrite NoBreak|]; reflexivity. Qed.
Lemma loop_false_context c condition body : hasBrk body=false ->
  branchContext (loopHeadContext c body) condition false=withFacts c (postF (boundsFacts c) (AguaL.While condition body)).
Proof. intro NoBreak; rewrite (@loop_false_facts (boundsFacts c) condition body NoBreak); reflexivity. Qed.
Theorem memory_loop_body c t path w l d budget condition body :
  MemoryState (branchContext (loopHeadContext c body) condition true) t w l d budget ->
  MemoryState (loopBodyContext c path condition body) t w l d budget.
Proof.
  intro State; eapply memory_recontext; [|exact State|exact (compiler_flow (memory_compiler State))].
  repeat split; reflexivity.
Qed.
Theorem memory_loop_backedge c t path p fuel w l l' d u budget condition body signal :
  MemoryState (loopHeadContext c body) t w l d budget ->
  MemoryState (withFacts (loopBodyContext c path condition body)
    (postF (boundsFacts (loopBodyContext c path condition body)) body)) t w l' u budget ->
  AguaL.step p (AguaL.exec p fuel) body l=AguaL.Ok (signal,l') ->
  MemoryState (loopHeadContext c body) t w l' u budget.
Proof.
  intros Head Body Run; eapply memory_recontext; [|exact Body|].
  - repeat split; reflexivity.
  - eapply flow_head_after; [exact (compiler_flow (memory_compiler Head))|exact Run].
Qed.
Theorem memory_loop_exit c t w l d budget condition body : DataStatement body ->
  MemoryState (branchContext (loopHeadContext c body) condition false) t w l d budget ->
  MemoryState (withFacts c (postF (boundsFacts c) (AguaL.While condition body))) t w l d budget.
Proof. intros Data State; rewrite <-loop_false_context; [exact State|apply data_no_break,Data]. Qed.
Print Assumptions memory_loop_backedge.
Print Assumptions memory_loop_exit.
End AguaLMemoryLoopContext.
