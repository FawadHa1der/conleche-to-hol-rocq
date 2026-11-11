(** Result padding writes only the represented result area. External bytes
    therefore survive the exact success status and caller-return path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare AguaL AguaLCompileContext AguaLCompileProgram AguaLTable
  AguaLResultsContract AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineCaller
  AguaLTrampolineStatus AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout AguaLTrampolineResultPhysical
  AguaLTrampolineFinish AguaLTrampolineExit AguaLCompilerOutcome AguaLExternalMask AguaLTrampolineExitFrame.
Import ListNotations X64Words X64 X64Layout X64Hoare AguaLCompileContext AguaLCompileProgram AguaLTable
  AguaLResultsContract AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineCaller
  AguaLTrampolineStatus AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout AguaLTrampolineResultPhysical
  AguaLTrampolineFinish AguaLTrampolineExit AguaLCompilerOutcome AguaLExternalMask AguaLTrampolineExitFrame.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineSuccessFrame.
Theorem success_run_frame prog (h:Host prog) G entry np count site okSite sp original target inputs vs m d P before :
  LayoutOk G -> np=entryArguments G -> TrampolineInput G inputs sp target original ->
  StatusLayout h entry site -> SuccessLayout h (layoutTable G) entry count okSite ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d ->
  MemRel G m (dmem d) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  (List.length vs<=count<=nres (layoutTable G))%nat ->
  (forall i,(i<count)%nat -> ResultAt (trampolineContext (layoutTable G) entry) d i (nth i vs (W 0))) ->
  OutsideLayout G P -> MemoryOn P before (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.Ok (vs,m)) (MemoryOn P before))
    (State d (labels (hostExecutable h) "ca_ok")).
Proof.
  intros L Arity Input Status Success Finish Saved Memory Table Count Values Outside Predicate;
    rewrite (success_label Success).
  eapply (@physical_pad_results G (trampolineContext (layoutTable G) entry) m d vs count L Memory eq_refl Table Count Values
    prog h (okSite+1) d); [exact (success_padding Success)|reflexivity|].
  intros u [Mem [Post Results]].
  assert (SavedU:CallerSaved G sp original target u).
  { eapply caller_saved_post with (top:=0); [exact Input|lia|exact Post|exact Saved]. }
  assert (Mask:MemoryOn P before (dmem u)).
  { eapply memory_on_trans; [exact Predicate|eapply memory_on_gpost with (top:=0); [exact Outside|lia|exact Post]]. }
  eapply (@status_jump_correct 0 u prog h (okSite+1+List.length (paddingCode (layoutTable G) entry count)) u);
    [exact (success_status Success)|reflexivity|].
  intros v ->; rewrite (status_finish_label Status); eapply finish_run_frame;
    [exact Arity|exact (input_stack_room Input)| |right; apply status_success; assumption|exact Finish|exact Mask].
  eapply caller_saved_frame with (d:=u); [reflexivity|reflexivity|exact SavedU].
Qed.
Print Assumptions success_run_frame.
End AguaLTrampolineSuccessFrame.
