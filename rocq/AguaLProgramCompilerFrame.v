(** Complete compiled program execution preserving arbitrary selected
    bytes outside the real layout and the two entry save intervals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare AguaL AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineLayout AguaLTrampolineExit AguaLTrampolineExecute AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLTrampolineExecuteFrame.
Import ListNotations X64Words X64 X64Layout X64Hoare AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineLayout AguaLTrampolineExit AguaLTrampolineExecute AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLTrampolineExecuteFrame.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLProgramCompilerFrame.
Theorem compile_program_frame_correct prog (h:Host prog) G p entry start fd fuel m vs sp original target P :
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> AguaL.nparams fd=entryArguments G ->
  DeclaredHeap (layoutTable G) m -> MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) ->
  (stackLow G+8<=stackHigh G)%nat -> (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  OutsideLayout G P -> OutsideEntry G sp P ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.run p fuel entry vs m) (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros L WF Lookup Whole Input Memory Arity Domain Minimum Room Fuel Outside EntryOutside.
  assert (Segs:TrampolineSegments prog (layoutTable G) entry (resultOf (resultsTable p) (nres (layoutTable G)) entry)
    (AguaL.nparams fd) start).
  { apply trampoline_segments; unfold compileProgram,compileProgramTables in Whole.
    rewrite (@entry_params_lookup p entry fd Lookup) in Whole; eapply segment_app_left,Whole. }
  rewrite (@trampoline_entry_label prog h (layoutTable G) entry _ (AguaL.nparams fd) start Segs).
  eapply (@entering_correct_frame G fd vs sp target original m P L Arity Input Memory EntryOutside prog h (start+1) original);
    [exact (segment_entering Segs)|reflexivity|].
  intros d [Entry Mask]; eapply trampoline_execute_frame; eassumption.
Qed.
Print Assumptions compile_program_frame_correct.
End AguaLProgramCompilerFrame.
