(** Compose actual body compilation, the end label, default result loads,
    and the return label. All normal/break/return/error transfers are linked
    to concrete Host addresses; no body-success or result oracle is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaL AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLTable AguaLFramedState AguaLControlFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract
  AguaLPhysicalDefaultResults AguaLFunctionBodyContract.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLTable AguaLFramedState AguaLControlFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract
  AguaLPhysicalDefaultResults AguaLFunctionBodyContract.
Set Implicit Arguments.
Module AguaLFunctionBodyRefinement.
Lemma loadRes_control c k i n : loadRes (controlContext c) k i n=loadRes c k i n.
Proof. revert i; induction n as [|n IH]; intro i; cbn [loadRes]; [reflexivity|rewrite IH; reflexivity]. Qed.
Theorem function_commands_refines G c p fuel l d F budget fd : LayoutOk G ->
  breakLabel c=endLabel c -> tailFrame c=None -> (resultCount c<=nres (layoutTable G))%nat ->
  StatementExecRefines G c 0 p fuel l d F budget (AguaL.body fd) ->
  FunctionCommandsRefines G c p fuel l d F fd.
Proof.
  intros L End NoTail Count Body prog h k K Code Conts.
  assert (BodyCode:Segment prog k (compileS c 0 (AguaL.body fd))).
  { eapply segment_app_left; exact Code. }
  assert (Suffix:Segment prog (k+List.length (compileS c 0 (AguaL.body fd)))
    ([Label (endLabel c)]++loadRes c 0 0 (resultCount c)++[Label (returnLabel c)])).
  { eapply segment_app_right; exact Code. }
  set (j:=(k+List.length (compileS c 0 (AguaL.body fd)))%nat) in *.
  pose proof (@segment_tail prog j (Label (endLabel c)) _ Suffix) as Rest.
  pose proof (@segment_app_left prog (Datatypes.S j) _ _ Rest) as Loads.
  pose proof (@segment_app_right prog (Datatypes.S j) _ _ Rest) as Last.
  assert (EndAt:labels (hostExecutable h) (endLabel c)=addrOf h (Datatypes.S j)).
  { exact (segment_label h Suffix). }
  assert (Zero:addrOf h (Datatypes.S j)=addrOf h j).
  { apply (@labelSizeZero prog h j (endLabel c)); exact (segment_head Suffix). }
  assert (ReturnAt:labels (hostExecutable h) (returnLabel c)=addrOf h (k+List.length (functionCommands c fd))).
  { unfold functionCommands; rewrite !app_assoc.
    apply end_label_address; unfold functionCommands in Code; rewrite !app_assoc in Code; exact Code. }
  assert (Done:addrOf h (Datatypes.S j+List.length (loadRes c 0 0 (resultCount c)))=
    addrOf h (k+List.length (functionCommands c fd))).
  { rewrite <-ReturnAt, (segment_label h Last).
    symmetry; apply (@labelSizeZero prog h _ (returnLabel c)); exact (segment_head Last). }
  assert (Default:forall signal l' u,AguaL.retVal signal=[] -> AguaL.exec p fuel (AguaL.body fd) l=AguaL.Ok (signal,l') ->
    ControlFrame G c l' u F budget -> SPost G F d u ->
    Eventually (hostExecutable h) K (State u (addrOf h j))).
  { intros signal l' u Empty Run Frame Post; rewrite <-Zero.
    pose proof (@physical_default_results G (controlContext c) l' u F budget L Frame Count) as Load.
    cbn [controlContext withFacts resultCount] in Load; rewrite loadRes_control in Load.
    eapply (Load prog h (Datatypes.S j) u K).
    - exact Loads.
    - reflexivity.
    - intros v [Memory [After Out]].
      change (Eventually (hostExecutable h) K (State v (addrOf h (Datatypes.S j+List.length (loadRes c 0 0 (resultCount c)))))).
      rewrite Done; eapply function_success; [exact Conts|exact Run|exact Memory|eapply spost_trans; [exact Post|exact After]|].
      rewrite Empty; exact Out. }
  apply (Body prog h k K BodyCode); constructor.
  - intros l' u Run Frame Post; apply (Default AguaL.Normal l' u); [reflexivity|exact Run|exact Frame|exact Post].
  - intros l' u Run Frame Post; rewrite End,EndAt,Zero; apply (Default AguaL.Broke l' u); [reflexivity|exact Run|exact Frame|exact Post].
  - intros vs l' u Run Memory Post Out; rewrite ReturnAt; eapply function_success; [exact Conts|exact Run|exact Memory|exact Post|exact Out].
  - intros e u Run Plain Post; eapply function_error; [exact Conts|exact Run|exact Plain|exact Post].
  - intros v u Run Post Value; eapply function_abort; [exact Conts|exact Run|exact Post|exact Value].
  - intros u Post; eapply function_exhausted; [exact Conts|exact Post].
  - intros Fw Tail; rewrite NoTail in Tail; discriminate.
Qed.
Print Assumptions function_commands_refines.
End AguaLFunctionBodyRefinement.
