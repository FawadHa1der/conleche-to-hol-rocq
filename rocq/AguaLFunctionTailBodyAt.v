(** Full body/default-results/epilogue composition in the actual program,
    including optimized tail exits that bypass this function's epilogue. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64ReturnHoare
  AguaL AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLTable AguaLFramedState AguaLControlFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract
  AguaLPhysicalDefaultResults AguaLFunctionBodyContract AguaLFunctionBodyRefinement AguaLFunctionReturnContract AguaLFunctionReturnRefinement
  AguaLPhysicalFrame AguaLPhysicalEpilogue AguaLPhysicalReturnAddress AguaLProtectedReturnWord AguaLStatementAt AguaLFunctionTailAt.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64ReturnHoare
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLTable AguaLFramedState AguaLControlFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract
  AguaLPhysicalDefaultResults AguaLFunctionBodyContract AguaLFunctionBodyRefinement AguaLFunctionReturnContract AguaLFunctionReturnRefinement
  AguaLPhysicalFrame AguaLPhysicalEpilogue AguaLPhysicalReturnAddress AguaLProtectedReturnWord AguaLStatementAt AguaLFunctionTailAt.
Set Implicit Arguments.
Module AguaLFunctionTailBodyAt.
Theorem function_tail_body_at prog (h:Host prog) G c p fuel l d budget fd target :
  let F:=physicalFunctionFrame fd in
  LayoutOk G -> breakLabel c=endLabel c -> (forall Fw,tailFrame c=Some Fw -> Fw=F) ->
  (resultCount c<=nres (layoutTable G))%nat -> FrameBounds G d F ->
  load 8 (dmem d) (address (frameTop d F))=Some (U target) ->
  StatementExecRefinesAt h G c 0 p fuel l d F budget (AguaL.body fd) ->
  FunctionTailRefinesAt h G c p fuel l d fd target.
Proof.
  intros F L End TailSize Count Bounds Return Body k K Whole Conts.
  assert (Code:Segment prog k (functionCommands c fd)) by (eapply segment_app_left; exact Whole).
  assert (Commands:FunctionConts G c F d (AguaL.exec p fuel (AguaL.body fd) l) h (k+List.length (functionCommands c fd)) K).
  { constructor.
    - intros signal l' u Run Memory Post Results.
      assert (ReturnU:load 8 (dmem u) (address (frameTop u F))=Some (U target)).
      { rewrite (spost_top Post),(@protected_return_word G d u F L Bounds Post); exact Return. }
      eapply (@physical_epilogue G c fd l' u target (AguaL.retVal signal) L (frame_bounds_spost Bounds Post) Memory Results ReturnU).
      + eapply segment_app_right; exact Whole.
      + reflexivity.
      + intros v [Mem [Returned Values]]; eapply function_return_success; [exact Conts|exact Run|exact Mem| |exact Values].
        eapply spost_trans_t; [exact Post|exact Returned].
    - intros e u Run Plain Post; eapply function_return_error; [exact Conts|exact Run|exact Plain|exact Post].
    - intros v u Run Post Value; eapply function_return_abort; [exact Conts|exact Run|exact Post|exact Value].
    - intros u Post; eapply function_return_exhausted; [exact Conts|exact Post]. }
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
      rewrite Done; eapply function_success; [exact Commands|exact Run|exact Memory|eapply spost_trans; [exact Post|exact After]|].
      rewrite Empty; exact Out. }
  apply (Body k K BodyCode); constructor.
  - intros l' u Run Frame Post; apply (Default AguaL.Normal l' u); [reflexivity|exact Run|exact Frame|exact Post].
  - intros l' u Run Frame Post; rewrite End,EndAt,Zero; apply (Default AguaL.Broke l' u); [reflexivity|exact Run|exact Frame|exact Post].
  - intros vs l' u Run Memory Post Out; rewrite ReturnAt; eapply function_success; [exact Commands|exact Run|exact Memory|exact Post|exact Out].
  - intros e u Run Plain Post; eapply function_error; [exact Commands|exact Run|exact Plain|exact Post].
  - intros v u Run Post Value; eapply function_abort; [exact Commands|exact Run|exact Post|exact Value].
  - intros u Post; eapply function_exhausted; [exact Commands|exact Post].
  - intros Fw Tail; split; [apply TailSize,Tail|].
    intros vs l' u ra Run Memory Post Out Address.
    pose proof (@protected_return_pres G d u F L Bounds (tp_memory Post)) as Preserved.
    rewrite Return in Preserved; rewrite Preserved in Address.
    assert (Target:ra=target) by (apply U_injective; inversion Address; reflexivity).
    subst ra; eapply function_return_success; [exact Conts|exact Run|exact Memory|exact Post|exact Out].
Qed.
Print Assumptions function_tail_body_at.
End AguaLFunctionTailBodyAt.
