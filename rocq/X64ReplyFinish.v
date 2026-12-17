(** Concrete ca_finish reads. CallerSaved need only hold at the
    check_a exit, before the three upper-result stores. Alternatively
    it follows from the entry and GPost connecting those two states. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64DeclineBytes X64DriverEntryBytes X64StackHoare X64CallHoare
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64InternalImage
  X64ReservedRows X64CheckerCallBytes X64CheckModeEntry X64FrontRejectSource
  X64ReplyRows X64ReplyResult X64ReplyStatus
  AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout AguaLStatementPost
  AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineCaller
  AguaLTrampolineRestore AguaLTrampolineFinish AguaLProtectedFinish
  AguaLTrampolineOutcome AguaLTrampolineExit
  AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64DeclineBytes X64StackHoare X64CallHoare
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64InternalImage
  X64ReservedRows X64CheckerCallBytes X64CheckModeEntry X64FrontRejectSource
  X64ReplyRows X64ReplyResult X64ReplyStatus
  AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout AguaLStatementPost
  AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineCaller
  AguaLTrampolineRestore AguaLTrampolineFinish AguaLProtectedFinish
  AguaLTrampolineOutcome AguaLTrampolineExit.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyFinish.
Local Opaque drive numericExecute checkerTable checkerImage checkOriginal.

Definition restored G original d :=
  finishState d (address (tableAddress G)) (regs original R15) (regs original RBX)
    (regs original R12) (regs original R13) (regs original R14) (regs original RBP).

Lemma actual_pop d r v target next :
  load 8 (dmem d) (regs d RSP) = Some (U v) ->
  forall bits, choose (Effect d target next (Pop (Reg r))) bits =
    Some (State (popState d r v) next,bits).
Proof.
  intros Load bits. unfold Effect. cbn [interp]. unfold readMem.
  rewrite Load, W_U, writeReg64. reflexivity.
Qed.
Lemma actual_read d r a v target next :
  load 8 (dmem d) (addr d a) = Some (U v) ->
  forall bits, choose (Effect d target next (Mov64 (Reg r) (RM (Mem a)))) bits =
    Some (State (setReg d r v) next,bits).
Proof.
  intros Load bits. unfold Effect. cbn [interp readOp readRM]. unfold readMem.
  rewrite Load, W_U, writeReg64. reflexivity.
Qed.
Lemma actual_ret d v target next :
  load 8 (dmem d) (regs d RSP) = Some (U v) ->
  forall bits, choose (Effect d target next Ret) bits =
    Some (State (setReg d RSP (add (regs d RSP) (W 8))) v,bits).
Proof.
  intros Load bits. unfold Effect. cbn [interp]. unfold readMem.
  rewrite Load, W_U. reflexivity.
Qed.

Lemma restore_slice b d pointer v15 vbx v12 v13 v14 vbp target :
  Slice (replyStart b) replyOctets (dmem d) ->
  load 8 (dmem d) (regs d RBP) = Some (U pointer) ->
  load 8 (dmem d) (add (regs d RBP) (W 8)) = Some (U v14) ->
  load 8 (dmem d) (add (add (regs d RBP) (W 8)) (W 8)) = Some (U vbp) ->
  load 8 (dmem d) (add (add (add (regs d RBP) (W 8)) (W 8)) (W 8)) = Some (U target) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 43008)) = Some (U v15) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 43016)) = Some (U vbx) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 43024)) = Some (U v12) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 43032)) = Some (U v13) ->
  Direct 9 (State d (finishPC b))
    (State (finishState d pointer v15 vbx v12 v13 v14 vbp) target).
Proof.
  intros Code Pointer V14 Vbp Target V15 Vbx V12 V13.
  set (a := finishTable d pointer).
  set (c := setReg a RBX vbx). set (e := setReg c R12 v12).
  set (f := setReg e R13 v13). set (g := setReg f R15 v15).
  set (h := popState g R14 v14). set (u := popState h RBP vbp).
  unfold finishPC.
  eapply (direct_step d (State (finishStack d) (offset (replyStart b) 31)) (reply_28 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity. }
  eapply (direct_step (finishStack d) (State a (offset (replyStart b) 33)) (reply_31 b) Code).
  { exact (actual_pop (finishStack d) R15 pointer _ _ Pointer). }
  eapply (direct_step a (State c (offset (replyStart b) 40)) (reply_33 b) Code).
  { exact (actual_read a RBX (slot R15 43016) vbx _ _ Vbx). }
  eapply (direct_step c (State e (offset (replyStart b) 47)) (reply_40 b) Code).
  { exact (actual_read c R12 (slot R15 43024) v12 _ _ V12). }
  eapply (direct_step e (State f (offset (replyStart b) 54)) (reply_47 b) Code).
  { exact (actual_read e R13 (slot R15 43032) v13 _ _ V13). }
  eapply (direct_step f (State g (offset (replyStart b) 61)) (reply_54 b) Code).
  { exact (actual_read f R15 (slot R15 43008) v15 _ _ V15). }
  eapply (direct_step g (State h (offset (replyStart b) 63)) (reply_61 b) Code).
  { exact (actual_pop g R14 v14 _ _ V14). }
  eapply (direct_step h (State u (offset (replyStart b) 64)) (reply_63 b) Code).
  { exact (actual_pop h RBP vbp _ _ Vbp). }
  eapply (direct_step u _ (reply_64 b) Code).
  { exact (actual_ret u target _ _ Target). }
  apply direct_end.
Qed.

Lemma table_read G d i off :
  layoutTable G = checkerTable -> 0%nat = entryArguments G ->
  off = 43008 + 8*Z.of_nat i ->
  addr (finishTable d (address (tableAddress G))) (slot R15 off) = address (tableEnd G+8*i).
Proof.
  intros Table Count Off.
  pose proof (@finish_table_slot G 0 d i Count) as Addr.
  unfold saveOffset in Addr. rewrite Table, (proj2 (proj2 checker_return_info)) in Addr.
  change (addr (finishTable d (address (tableAddress G)))
    (slot R15 (43008+8*Z.of_nat i)) = address (tableEnd G+8*i)) in Addr.
  rewrite Off. exact Addr.
Qed.

Theorem stored_restore b G sp original target d :
  Slice (replyStart b) replyOctets (dmem d) ->
  layoutTable G = checkerTable -> 0%nat = entryArguments G ->
  CallerSaved G sp original target d ->
  Direct 9 (State d (finishPC b)) (State (restored G original d) target).
Proof.
  intros Code Table Count [Saves BP]. unfold restored.
  eapply restore_slice; [exact Code|..].
  - rewrite BP. pose proof (saved_stack Saves (j:=0%nat) ltac:(cbn; lia)) as Load.
    cbn [stackSaves nth Nat.mul] in Load. rewrite Nat.add_0_r in Load. exact Load.
  - rewrite BP,add_address_eight. exact (saved_stack Saves (j:=1%nat) ltac:(cbn; lia)).
  - rewrite BP,!add_address_eight.
    replace (sp-24+8+8)%nat with (sp-24+8*2)%nat by lia.
    exact (saved_stack Saves (j:=2%nat) ltac:(cbn; lia)).
  - rewrite BP,!add_address_eight.
    replace (sp-24+8+8+8)%nat with (sp-24+8*3)%nat by lia.
    exact (saved_stack Saves (j:=3%nat) ltac:(cbn; lia)).
  - rewrite (table_read G d 0 43008 Table Count eq_refl).
    exact (saved_table Saves (j:=0%nat) ltac:(cbn; lia)).
  - rewrite (table_read G d 1 43016 Table Count eq_refl).
    exact (saved_table Saves (j:=1%nat) ltac:(cbn; lia)).
  - rewrite (table_read G d 2 43024 Table Count eq_refl).
    exact (saved_table Saves (j:=2%nat) ltac:(cbn; lia)).
  - rewrite (table_read G d 3 43032 Table Count eq_refl).
    exact (saved_table Saves (j:=3%nat) ltac:(cbn; lia)).
Qed.

Lemma inherited b G sp original m before a s :
  TrampolineInput G [] sp (imagePC b 55) original ->
  AtCheckA b G sp original m before a ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  CallerSaved G sp original (imagePC b 55) (machine s).
Proof.
  intros Input Entry Frame.
  exact (@caller_saved_post G [] sp original (imagePC b 55) (stackHigh G)
    (machine a) (machine s) Input (Nat.le_refl _) Frame (@branch_saved _ _ _ _ _ _ _ Entry)).
Qed.

Lemma route_pc b : imagePC b 55 = offset (routeStart b) 0.
Proof.
  rewrite offset_zero. unfold imagePC,startVirtual,routeStart. f_equal. lia.
Qed.

Theorem return_first b G sp original input pins s d :
  0 <= b -> 2633170 + b < wordModulus -> layoutTable G = checkerTable ->
  TrampolineInput G [] sp (imagePC b 55) original ->
  CallerSaved G sp original (imagePC b 55) (machine s) ->
  Status b G input pins s d ->
  let u := restored G original d in
  Direct 9 (State d (finishPC b)) (State u (offset (routeStart b) 0)) /\
  Returned G sp original (checkOriginal input pins) u /\
  Slice (routeStart b) routeOctets (dmem u) /\
  load 8 (dmem u) (callSP u) = Some (U (imagePC b 55)) /\
  dmem u = dmem d /\ regs u RAX = regs d RAX /\ regs u RDX = regs d RDX.
Proof.
  intros Low High Table Input Saved [Image Frame Reply] u.
  pose proof (@caller_saved_post G [] sp original (imagePC b 55) (stackHigh G)
    _ d Input (Nat.le_refl _) Frame Saved) as Later.
  pose proof (stored_restore b G sp original (imagePC b 55) d
    (reply_slice b _ Low High Image) Table (input_count Input) Later) as Run.
  split; [rewrite <- route_pc; exact Run|].
  pose proof (finish_values d (address (tableAddress G)) (regs original R15) (regs original RBX)
    (regs original R12) (regs original R13) (regs original R14) (regs original RBP))
    as [Mem [V15 [Vbx [V12 [V13 [V14 [Vbp [Vax [Vdx SP]]]]]]]]].
  pose proof (input_stack_room Input) as Room.
  rewrite (caller_base Later), !add_address_eight in SP.
  replace (sp-24+8+8+8+8)%nat with (sp+8)%nat in SP by lia.
  assert (Back : regs u RSP = address (sp+8)) by exact SP.
  split.
  - constructor; [exact Back|exact V15|exact Vbx|exact V12|exact V13|exact V14|exact Vbp|].
    unfold u, restored. apply finish_program_outcome. exact Reply.
  - split; [exact (route_slice b _ Low High Image)|]. split.
    + unfold callSP. rewrite Back, <- add_address_eight.
      rewrite X64DriverEntryBytes.stack_round_trip.
      pose proof (saved_stack (caller_words Later) (j:=3%nat) ltac:(cbn; lia)) as Return.
      replace (sp-24+8*3)%nat with sp in Return by lia. exact Return.
    + exact (conj Mem (conj Vax Vdx)).
Qed.
End X64ReplyFinish.
