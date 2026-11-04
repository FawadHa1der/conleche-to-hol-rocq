(** Actual general if/else instructions compose the selected recursively
    proved body, restore the join fact map, and propagate real error exits. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Hoare X64BranchHoare X64ExitHoare X64IfHoare AguaL AguaLBce AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLConditionCommand AguaLIfCommand AguaLCompilerWF AguaLFlowState AguaLCompilerState
  AguaLStableBases AguaLSteadyRegisters AguaLMemoryState AguaLMemoryContext AguaLMemoryCondition AguaLNormalStatement.
Import ListNotations X64Hoare X64BranchHoare X64ExitHoare X64IfHoare AguaLBce AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLConditionCommand AguaLIfCommand AguaLCompilerWF AguaLFlowState AguaLCompilerState
  AguaLStableBases AguaLSteadyRegisters AguaLMemoryState AguaLMemoryContext AguaLMemoryCondition AguaLNormalStatement.
Set Implicit Arguments.
Module AguaLMemoryIf.
Lemma step_ite_value p fuel condition a b l value : AguaL.evalC condition l=AguaL.Ok value ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Ite condition a b) l=AguaL.step p (AguaL.exec p fuel) (if value then a else b) l.
Proof. intro E; cbn [AguaL.step]; rewrite E; destruct value; reflexivity. Qed.
Lemma selected_code c path condition a b (value:bool) :
  (if value then compileS (branchContext c condition true) (child path 4) a else compileS (branchContext c condition false) (child path 5) b)=
  compileS (branchContext c condition value) (child path (if value then 4 else 5)) (if value then a else b).
Proof. destruct value; reflexivity. Qed.
Theorem memory_if c t path p fuel w l d budget condition a b : MemoryState c t w l d budget ->
  specialAbortIte c a b=false -> condWF (localsCount c) t condition=true -> (tempsC condition<=budget)%nat ->
  (forall value:bool,NormalSignal p fuel (if value then a else b)) ->
  (forall value u,MemoryState (branchContext c condition value) t w l u budget ->
    NormalRefines (branchContext c condition value) t (child path (if value then 4 else 5)) p fuel w l u budget (if value then a else b)) ->
  NormalRefines c t path p fuel w l d budget (AguaL.Ite condition a b).
Proof.
  intros State General WF Bound Signals Body.
  pose proof (@memory_condition c t (child path 3) w l d budget condition false (label c path "E"%string) State WF Bound) as Cond.
  unfold NormalRefines; destruct (AguaL.evalC condition l) as [value|err] eqn:E.
  - rewrite (@step_ite_value p fuel condition a b l value E).
    replace (Bool.eqb value false) with (negb value) in Cond by (destruct value; reflexivity).
    destruct (AguaL.step p (AguaL.exec p fuel) (if value then a else b) l) as [[signal last]|err] eqn:B.
    + pose proof (Signals value l) as Signal; rewrite B in Signal; subst signal; split; [reflexivity|].
      rewrite (@compile_ite_general c path condition a b General); unfold generalIte.
      eapply if_triple with (choose:=value); [exact Cond|]; rewrite selected_code.
      intros prog host k mid K Code [_ [Memory Bases]] Next.
      specialize (Body value mid Memory); unfold NormalRefines in Body; rewrite B in Body.
      eapply (proj2 Body); [exact Code|reflexivity|]; intros out [Result Bases']; apply Next; split.
      * eapply memory_recontext; [|exact Result|].
        -- unfold branchContext; repeat split; reflexivity.
        -- eapply flow_post; [exact (compiler_flow (memory_compiler State))|rewrite (@step_ite_value p fuel condition a b l value E); exact B].
      * eapply steady_trans with (c':=branchContext c condition value); [reflexivity|exact Bases|exact Bases'].
    + split; [pose proof (Signals value l) as Error; rewrite B in Error; exact Error|].
      rewrite (@compile_ite_general c path condition a b General); unfold generalIte,Exits.
      eapply if_branch with (choose:=value); [exact Cond|]; rewrite selected_code.
      intros prog host k mid K Code [_ [Memory Bases]] Next.
      specialize (Body value mid Memory); unfold NormalRefines in Body; rewrite B in Body.
      eapply (proj2 Body); [exact Code|reflexivity|exact Next].
  - cbn [AguaL.step]; rewrite E; cbn [AguaL.bind]; destruct Cond as [Err Exit]; split; [exact Err|].
    rewrite (@compile_ite_general c path condition a b General); unfold generalIte,ifCode; apply exits_suffix,Exit.
Qed.
Print Assumptions memory_if.
End AguaLMemoryIf.
