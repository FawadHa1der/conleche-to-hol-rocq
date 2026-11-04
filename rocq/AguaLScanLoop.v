(** Finite termination and source scanN refinement of the actual nonempty
    scan loop. Every recursive step follows its real backward branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64RegFrame X64BranchHoare
  AguaL AguaLCompileBlocks AguaLGenContract AguaLCopyWordArrays AguaLScanSource AguaLScanAdvance AguaLScanIteration AguaLScanInvariant.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64RegFrame X64BranchHoare
  AguaLCompileBlocks AguaLGenContract AguaLCopyWordArrays AguaLScanSource AguaLScanAdvance AguaLScanIteration AguaLScanInvariant.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanLoop.
Lemma scan_head_address p (h:Host p) k begin finish off endOp : Segment p k (scanIteration begin finish off endOp) ->
  labels (hostExecutable h) begin=addrOf h k.
Proof.
  intro Code; unfold scanIteration,scanLoop in Code; cbn [app] in Code.
  rewrite (segment_label h Code),(@labelSizeZero p h k begin (segment_head Code)); reflexivity.
Qed.
Lemma scan_stopped_result bs classes off endOp d t endValue n b : ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) ->
  AguaL.getZ bs (U (regs d RAX))=Some b -> ScanIterationResult classes b d t -> classZero classes b=false ->
  RegValue scanRegs d t RAX (W (AguaL.scanN bs classes (U (regs d RAX)) (U endValue))).
Proof.
  intros P Read Step Zero; constructor; [exact (scan_iteration_frame Step)|].
  rewrite (scan_iteration_index Step),Zero.
  rewrite (@scanN_step bs classes (U (regs d RAX)) (U endValue) b ltac:(pose proof (sl_distance P); rewrite Nat2Z.inj_succ in H; lia) Read).
  change (regs d RAX=W (if classZero classes b then AguaL.scanN bs classes (U (regs d RAX)+1) (U endValue) else U (regs d RAX))).
  rewrite Zero,W_U; reflexivity.
Qed.
Lemma scan_last_result bs classes off endOp d t endValue b : ScanLoopPre bs classes off endOp d endValue 1 ->
  AguaL.getZ bs (U (regs d RAX))=Some b -> ScanIterationResult classes b d t -> classZero classes b=true ->
  RegValue scanRegs d t RAX (W (AguaL.scanN bs classes (U (regs d RAX)) (U endValue))).
Proof.
  intros P Read Step Zero; constructor; [exact (scan_iteration_frame Step)|].
  rewrite (scan_iteration_index Step),Zero.
  rewrite (@scanN_step bs classes (U (regs d RAX)) (U endValue) b ltac:(pose proof (sl_distance P); change (U endValue=U (regs d RAX)+1) in H; lia) Read).
  change (add (regs d RAX) (W 1)=W (if classZero classes b then AguaL.scanN bs classes (U (regs d RAX)+1) (U endValue) else U (regs d RAX))).
  rewrite Zero; pose proof (sl_distance P) as Distance; change (U endValue=U (regs d RAX)+1) in Distance.
  rewrite <-Distance,scanN_done; rewrite <-(W_U (add (regs d RAX) (W 1))),index_next_unsigned by exact (scan_index_room P).
  rewrite Distance; reflexivity.
Qed.
Lemma scan_result_iteration bs classes off endOp d mid t endValue n b :
  ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) -> AguaL.getZ bs (U (regs d RAX))=Some b ->
  ScanIterationResult classes b d mid -> classZero classes b=true ->
  RegValue scanRegs mid t RAX (W (AguaL.scanN bs classes (U (regs mid RAX)) (U endValue))) ->
  RegValue scanRegs d t RAX (W (AguaL.scanN bs classes (U (regs d RAX)) (U endValue))).
Proof.
  intros P Read Step Zero Tail; constructor.
  - eapply frame_continue; [exact (scan_iteration_frame Step)|exact (rv_frame Tail)|auto].
  - rewrite (rv_value Tail),(scan_iteration_index Step),Zero,index_next_unsigned by exact (scan_index_room P).
    rewrite (@scanN_step bs classes (U (regs d RAX)) (U endValue) b ltac:(pose proof (sl_distance P); rewrite Nat2Z.inj_succ in H; lia) Read).
    change (W (AguaL.scanN bs classes (U (regs d RAX)+1) (U endValue))=
      W (if classZero classes b then AguaL.scanN bs classes (U (regs d RAX)+1) (U endValue) else U (regs d RAX))).
    rewrite Zero; reflexivity.
Qed.
Theorem scanLoop_nonempty n : forall bs classes off endOp d endValue begin finish,
  ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) ->
  Triple (scanIteration begin finish off endOp) (fun t=>t=d)
    (fun t=>RegValue scanRegs d t RAX (W (AguaL.scanN bs classes (U (regs d RAX)) (U endValue)))).
Proof.
  induction n as [|n IH]; intros bs classes off endOp d endValue begin finish P;
    destruct (scan_current_defined P) as [b Read];
    pose proof (@scanIteration_correct begin finish off endOp d bs classes b endValue
      (sl_bytes P) (sl_classes P) (sl_table_size P) Read (sl_end P) (sl_free P)) as Once;
    rewrite (scan_back_count P) in Once.
  - destruct (classZero classes b) eqn:Zero; cbn [andb Nat.ltb] in Once;
      eapply triple_weaken; [intros t Eq; exact Eq| |exact Once|intros t Eq; exact Eq| |exact Once].
    + intros t Step; eapply scan_last_result; eauto.
    + intros t Step; eapply scan_stopped_result; eauto.
  - destruct (classZero classes b) eqn:Zero; cbn [andb Nat.ltb] in Once.
    + intros p h k current K Code Same Next; subst current.
      eapply Once; [exact Code|reflexivity|]; intros mid Step.
      rewrite (@scan_head_address p h k begin finish off endOp Code).
      eapply (IH bs classes off endOp mid endValue begin finish).
      * eapply scan_tail_pre; [exact P|exact Step|exact Zero].
      * exact Code.
      * reflexivity.
      * intros t Tail; apply Next; eapply scan_result_iteration; [exact P|exact Read|exact Step|exact Zero|exact Tail].
    + eapply triple_weaken; [intros t Eq; exact Eq| |exact Once].
      intros t Step; eapply scan_stopped_result; eauto.
Qed.
Print Assumptions scanLoop_nonempty.
End AguaLScanLoop.
