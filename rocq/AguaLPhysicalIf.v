(** Actual general if/else control flow composes physical branch contracts,
    restores the join analysis facts, and protects caller memory on errors. *)
From Stdlib Require Import Strings.String Bool.Bool.
From ConLeche Require Import X64Hoare X64BranchHoare X64JumpHoare X64IfHoare AguaL AguaLBce AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLCompilerState AguaLFlowState AguaLIfCommand
  AguaLMemoryIf AguaLNormalStatement AguaLFramedState AguaLFramedCondition AguaLStatementPost AguaLPhysicalLayout AguaLPhysicalNormal.
Import X64Hoare X64BranchHoare X64JumpHoare X64IfHoare AguaLBce AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLCompilerState AguaLFlowState AguaLIfCommand
  AguaLMemoryIf AguaLNormalStatement AguaLFramedState AguaLFramedCondition AguaLStatementPost AguaLPhysicalLayout AguaLPhysicalNormal.
Set Implicit Arguments.
Module AguaLPhysicalIf.
Theorem physical_if G c path p fuel l d F budget condition a b : LayoutOk G -> FramedState G c l d F budget ->
  specialAbortIte c a b=false -> condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  (forall value:bool,NormalSignal p fuel (if value then a else b)) ->
  (forall value u,FramedState G (branchContext c condition value) l u F budget ->
    PhysicalNormal G (branchContext c condition value) (child path (if value then 4 else 5)) p fuel l u F budget (if value then a else b)) ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.Ite condition a b).
Proof.
  intros L State General WF Bound Signals Body.
  pose proof (@framed_condition G c (child path 3) l d F budget condition false (label c path "E"%string) L State WF Bound) as Cond.
  unfold PhysicalNormal; destruct (AguaL.evalC condition l) as [value|err] eqn:E.
  - rewrite (@step_ite_value p fuel condition a b l value E).
    replace (Bool.eqb value false) with (negb value) in Cond by (destruct value; reflexivity).
    destruct (AguaL.step p (AguaL.exec p fuel) (if value then a else b) l) as [[signal last]|err] eqn:B.
    + pose proof (Signals value l) as Signal; rewrite B in Signal; subst signal; split; [reflexivity|].
      rewrite (@compile_ite_general c path condition a b General); unfold generalIte.
      eapply if_triple with (choose:=value); [exact Cond|]; rewrite selected_code.
      intros prog host k mid K Code [Memory Post] Next.
      specialize (Body value mid Memory); unfold PhysicalNormal in Body; rewrite B in Body.
      eapply (proj2 Body); [exact Code|reflexivity|]; intros out [Result Post']; apply Next; split.
      * eapply framed_recontext; [|exact Result|].
        -- unfold branchContext; repeat split; reflexivity.
        -- eapply flow_post; [exact (compiler_flow (framed_compiler State))|rewrite (@step_ite_value p fuel condition a b l value E); exact B].
      * eapply spost_trans; [exact Post|exact Post'].
    + split; [pose proof (Signals value l) as Error; rewrite B in Error; exact Error|].
      rewrite (@compile_ite_general c path condition a b General); unfold generalIte.
      eapply if_branch with (choose:=value); [exact Cond|]; rewrite selected_code.
      intros prog host k mid K Code [Memory Post] Next.
      specialize (Body value mid Memory); unfold PhysicalNormal in Body; rewrite B in Body.
      eapply (proj2 Body); [exact Code|reflexivity|]; intros out Post'; apply Next.
      eapply spost_trans_g; [exact Post|exact Post'].
  - cbn [AguaL.step]; rewrite E; cbn [AguaL.bind]; destruct Cond as [Err Exit]; split; [exact Err|].
    rewrite (@compile_ite_general c path condition a b General); unfold generalIte,ifCode; apply branch_taken_suffix,Exit.
Qed.
Print Assumptions physical_if.
End AguaLPhysicalIf.
