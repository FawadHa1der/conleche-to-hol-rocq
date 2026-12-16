(** The output CALL, import jump and argument strings at the buffered
    layout. Reuse the layout-independent request and byte theorems. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64CallHoare
  X64PrintGuard X64OutputSteps X64OutputFrame X64OutputBoundary X64OutputExecution
  X64CallerExecution X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  X64MainAdvance X64MainTest32 X64MainDec32 X64MainMapDecode X64MainCloseDecode X64MainReadNop
  X64MainJointFrame X64MainEntryMemory X64MainStreamUpper X64Resident X64MainReturnFrame
  X64OutputReturn X64OutputService AguaLPhysicalLayout AguaLGenLea AguaLStackFrames
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker AguaLDriverPhaseHeap
  AguaLPendingDriver AguaLSourceOutput AguaLELFSourceOutput AguaLPrintedArgs
  AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFBufferedGuard.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64CallHoare
  X64PrintGuard X64OutputSteps X64OutputFrame X64OutputBoundary X64OutputExecution
  X64CallerExecution X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  X64MainAdvance X64MainTest32 X64MainDec32 X64MainMapDecode X64MainCloseDecode X64MainReadNop
  X64MainJointFrame X64MainEntryMemory X64MainStreamUpper X64Resident X64MainReturnFrame
  X64OutputReturn X64OutputService AguaLPhysicalLayout AguaLGenLea AguaLStackFrames
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker AguaLDriverPhaseHeap
  AguaLPendingDriver AguaLSourceOutput AguaLELFSourceOutput AguaLPrintedArgs
  AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFBufferedGuard.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedRequest.

Local Opaque W U checkerText site sourceLine statusOf lineBytes
  allocBase allocSize inputAddr pinPointer readExecute pltExecute outputExecute.

Lemma plt_read n s bits result :
  drive pltExecute n s bits = Some result ->
  drive readExecute n s bits = Some result.
Proof.
  intro Run. apply lift_close, lift_map, lift_argv, lift_test, lift_loop, lift_plt. exact Run.
Qed.

Lemma output_read n s bits result :
  drive outputExecute n s bits = Some result ->
  drive readExecute n s bits = Some result.
Proof. intro Run. apply plt_read, lift_caller, lift_output. exact Run. Qed.

Lemma buffered_output_image f b sp d out :
  StackRoom b sp -> StackTop sp -> regs d RSP = address (sp+376) ->
  ImageAt f b (dmem d) -> Output b d out -> ImageAt f b (dmem (machine out)).
Proof.
  intros (Low & Above & Fit) Top SP Before Result. unfold StackTop in Top.
  assert (Slot : callSP d = address (sp+368)).
  { unfold callSP. rewrite SP.
    replace (address (sp+376)) with (add (address (sp+368)) (W 8)).
    - apply add_sub_restore.
    - unfold address. rewrite W_add_W. apply (f_equal W). lia. }
  rewrite (output_frame _ _ _ Result), Slot. apply keep_store; [exact Low|lia|lia|exact Before].
Qed.

Definition Seen input pins final branch out l :=
  Corresponds input pins 4194304 (machine final) (machine branch) out l /\
  (AcceptRequest out <-> regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
  (pc branch = W (1499863+4194304) <-> AcceptRequest out) /\
  (regs (machine final) RDX = W 1 <-> l = Exhausted) /\
  (regs (machine final) RDX <> W 1 -> l = sourceLine input pins).

Lemma selected_bytes f value input pins final branch out l :
  Image f -> Corresponds input pins 4194304 (machine final) (machine branch) out l ->
  Requested f value branch out l ->
  let called := dispatched value (machine branch) out in
  HasReturn called /\ Invocation value called (lineBytes l).
Proof.
  intros (File & _ & _ & _ & _ & Names & _)
    [_ [Ev [_ Call]]] [Args [_ [_ [Entry _]]]] called.
  destruct (output_imports _ _ (checker_slices_at _ _ File) Names)
    as [_ [_ [Print Put]]].
  split; [exact (call_return _ _ _ Call)|].
  refine (invocation input pins called value l Ev Args _).
  change (value (slot (machine branch)) = value (if putsLine l then 2642560 else 2642472)).
  exact (f_equal value (selected_pointer f (machine branch) l Print Put Entry)).
Qed.

Definition Request f value sp entry input pins final branch out l :=
  let called := dispatched value (machine branch) out in
  Seen input pins final branch out l /\ Requested f value branch out l /\
  HasReturn called /\ Invocation value called (lineBytes l) /\
  ImageAt f 4194304 (dmem (machine out)) /\
  Output 4194304 (machine branch) out /\
  (forall target resumed, Incoming sp (dmem entry) target ->
    Restores 4194304 called resumed -> LibraryReturn 4194304 out resumed target).

Theorem buffered_request f value sp input pins old entry final branch rest :
  Image f -> StackRoom 4194304 sp -> StackTop sp ->
  CheckerReturn 4194304 (allocBase 4194304 input) allocSize (inputAddr 4194304)
    (pinPointer 4194304) sp input pins entry (returnPC 4194304) final ->
  Branched f 4194304 value sp input pins old entry final branch ->
  exists n out last l, (n <= 25)%nat /\
    drive readExecute n branch (skip (skip rest)) = Some (out,last) /\
    drive readExecute 1 out last = Some (dispatched value (machine branch) out,last) /\
    Request f value sp entry input pins final branch out l.
Proof.
  intros Binary Stack Top Return (Taken & PC & Arg1 & Arg2 & SP & Prior & Slot & Kept & Words).
  pose proof Binary as (File & _ & _ & Slice & PLT & Names & DataOK).
  pose proof Stack as (Low & Above & Fit).
  destruct (print_output f 4194304 branch (skip (skip rest)) PC Prior Slot Slice)
    as (n & out & last & Cost & Send & Result).
  pose proof (buffered_output_image _ _ _ _ _ Stack Top SP Prior Result) as After.
  pose proof (resident_output 4194304 sp _ _ out Low Above
    ltac:(unfold StackTop in Top; lia) SP Kept Result) as Retained.
  pose proof (load_plt f checkerText 4194304 value (background 4194304 sp input old) _
    (checker_slices_at _ _ File) Low ltac:(lia) Retained PLT) as Loaded.
  pose proof (plt_dispatch 4194304 value (machine branch) out last Result Loaded) as Jump.
  pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Reply.
  destruct (classify_call _ _ _ _ _ _ _ _ _ Reply Arg1 Arg2 Result) as [l Match].
  pose proof (request_iff _ _ _ _ _ _ Match) as Accepted.
  assert (Asked : Requested f value branch out l).
  { split; [exact (read_arguments _ _ _ _ _ _ _ _ DataOK Prior After Match)|].
    pose proof (dispatch_import f checkerText 4194304 value (machine branch) out
      (checker_slices_at _ _ File) Names Loaded) as Imports.
    rewrite (import_kind _ _ _ (proj2 (proj2 (proj2 Match))) (stub_pc _ _ _ Result))
      in Imports. exact Imports. }
  destruct (selected_bytes _ _ _ _ _ _ _ _ Binary Match Asked) as [Saved Payload].
  exists n,out,last,l. split; [exact Cost|].
  split; [exact (output_read _ _ _ _ Send)|]. split; [exact (plt_read _ _ _ _ Jump)|].
  split.
  { split; [exact Match|]. split; [exact Accepted|]. split.
    - split.
      + intro Guard. exact (proj2 Accepted (proj1 Taken Guard)).
      + intro Arg. exact (proj2 Taken (proj1 Accepted Arg)).
    - split; [|exact (live_result _ _ _ _ _ _ _ Match)].
      destruct (proj1 Match) as [[ExhaustedFlag Line]|[Live [_ NotExhausted]]].
      + split; intros; assumption.
      + split; [intro E; exact (False_rect _ (Live E))|
          intro E; exact (False_rect _ (NotExhausted E))]. }
  split; [exact Asked|]. split; [exact Saved|]. split; [exact Payload|].
  split; [exact After|]. split; [exact Result|]. intros target resumed Original Restored.
  exact (restore_return 4194304 sp (dmem entry) (machine branch) out
    (dispatched value (machine branch) out) resumed target
    (after_call _ _ _ _ _ Words Result) Original eq_refl (proj1 (next_return _ _ _ Result))
    (output_loaded _ _ _ After Slice) Restored).
Qed.

End AguaLELFBufferedRequest.
