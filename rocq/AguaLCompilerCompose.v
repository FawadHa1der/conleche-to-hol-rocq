(** Composition of the actual compileE binary fallback, including the spill,
    recursive right operand, reload and all nine binary instruction sequences.
    Recursive code contracts are induction hypotheses; temporary preservation
    is derived from byte-memory frames, not assumed as a machine primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory
  X64Layout X64CompilerBin X64Hoare X64Frames AguaL AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64Layout
  X64CompilerBin X64Hoare X64Frames AguaLCompilerLeaf.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerCompose.
Definition emptyRegion (_ : word) : Prop := False.
Definition saved d tmp := setMem d (store 8 (dmem d) (addr d (slot RSP tmp)) (U (regs d RAX))).
Definition reloadBin op tmp := [
  Instruction (Mov64 (Reg RCX) (RM (Reg RAX)));
  Instruction (Mov64 (Reg RAX) (RM (Mem (slot RSP tmp))))] ++ binCode op.
Definition fallbackBin ca cb op tmp := ca ++
  [Instruction (Mov64 (Mem (slot RSP tmp)) (RM (Reg RAX)))] ++ cb ++ reloadBin op tmp.

Lemma slot_rsp_frame A d t tmp : Frame A d t -> addr t (slot RSP tmp)=addr d (slot RSP tmp).
Proof. intro H; unfold addr,slot; cbn [base index displacement]; now rewrite (frame_rsp H). Qed.
Lemma frame_two_moves d a :
  Frame emptyRegion d (setReg (setReg d RCX (regs d RAX)) RAX a).
Proof.
  eapply frame_weaken; [|eapply (frame_trans (A:=emptyRegion) (B:=emptyRegion));
    apply frame_setReg; unfold scratch; auto].
  unfold union,emptyRegion; tauto.
Qed.
Theorem reloadBin_correct op tmp d a b :
  load 8 (dmem d) (addr d (slot RSP tmp))=Some (U a) -> regs d RAX=b ->
  Triple (reloadBin op tmp) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (evalBin op a b)).
Proof.
  intros L V p h k t K C E N; subst t.
  unfold reloadBin in C. eapply ev_movRR; [eapply segment_instruction; exact C|].
  eapply ev_movRM; [eapply segment_instruction; exact (segment_tail C)| |].
  - cbn [machine dmem setReg].
    replace (addr (setReg d RCX (regs d RAX)) (slot RSP tmp)) with (addr d (slot RSP tmp)).
    + exact L.
    + symmetry; apply (slot_rsp_frame (A:=emptyRegion)). apply frame_setReg; unfold scratch; auto.
  - rewrite W_U.
    eapply binCode_correct; [exact (segment_tail (segment_tail C))|].
    intros u R.
    assert (VR : ValueFrame emptyRegion d u (evalBin op a b)).
    { pose proof (frame_binResult emptyRegion R) as [F U].
      constructor.
      - eapply frame_weaken; [|eapply frame_trans; [apply frame_two_moves|exact F]].
        unfold union,emptyRegion; tauto.
      - cbn [machine regs setReg] in U. rewrite putReg_same,putReg_other,putReg_same,V in U by discriminate.
        exact U. }
    specialize (N u VR). unfold reloadBin in N; rewrite List.length_app in N.
    cbn [List.length] in N.
    replace (k+(2+List.length (binCode op)))%nat with
      (Datatypes.S (Datatypes.S k)+List.length (binCode op))%nat in N by lia.
    exact N.
Qed.

(** Fa describes the left operand's temporary writes; Fb describes the right
    operand's writes. The spill word must be excluded from Fb. This is the
    stack-level separation discharged by the compiler's temporary allocator. *)
Theorem fallbackBin_correct ca cb op tmp start a b Fa Fb :
  Triple ca (fun d=>d=start)
    (fun d=>ValueFrame Fa start d a /\ exists old,load 8 (dmem d) (addr d (slot RSP tmp))=Some old) ->
  (forall d, ValueFrame Fa start d a ->
    (exists old,load 8 (dmem d) (addr d (slot RSP tmp))=Some old) ->
    Triple cb (fun t=>t=saved d tmp) (fun t=>ValueFrame Fb (saved d tmp) t b)) ->
  (forall i,(i<8)%nat -> ~Fb (offset (addr start (slot RSP tmp)) i)) ->
  Triple (fallbackBin ca cb op tmp) (fun d=>d=start)
    (fun t=>ValueFrame (union (union Fa (region (addr start (slot RSP tmp)) 8)) Fb)
      start t (evalBin op a b)).
Proof.
  intros A B Disj p h k d K C E N; subst d.
  unfold fallbackBin in C.
  eapply A; [eapply segment_app_left; exact C|reflexivity|].
  intros da [FA Owned]. pose proof (@segment_app_right p k ca _ C) as Tail.
  cbn [List.app] in Tail.
  destruct Owned as [old O].
  eapply ev_movMR; [eapply segment_instruction; exact Tail|exact O|].
  change (Eventually (hostExecutable h) K
    (State (saved da tmp) (addrOf h (Datatypes.S (k+List.length ca))))).
  pose proof (segment_tail Tail) as Body.
  eapply (B da FA (ex_intro _ old O)); [eapply segment_app_left; exact Body|reflexivity|].
  intros db FB.
  assert (AddrA : addr da (slot RSP tmp)=addr start (slot RSP tmp)) by (apply (slot_rsp_frame (A:=Fa)),(value_frame FA)).
  assert (AddrB : addr db (slot RSP tmp)=addr da (slot RSP tmp)).
  { rewrite (slot_rsp_frame tmp (value_frame FB)); reflexivity. }
  assert (LoadB : load 8 (dmem db) (addr db (slot RSP tmp))=Some (U a)).
  { rewrite AddrB.
    rewrite (@frame_load Fb (saved da tmp) db (addr da (slot RSP tmp)) 8 (value_frame FB)).
    - unfold saved; cbn [dmem setMem]. rewrite load_store_word,(value_rax FA); reflexivity.
    - intros i I; rewrite AddrA; apply Disj,I. }
  eapply (@reloadBin_correct op tmp db a b LoadB (value_rax FB)).
  - eapply segment_app_right; exact Body.
  - reflexivity.
  - intros out FO.
    assert (AllFrame : Frame (union (union Fa (region (addr start (slot RSP tmp)) 8)) Fb) start out).
    { pose proof (frame_store 8 da (addr da (slot RSP tmp)) (U (regs da RAX))) as FS.
      change (Frame (region (addr da (slot RSP tmp)) 8) da (saved da tmp)) in FS.
      rewrite AddrA in FS.
      eapply frame_weaken; [|eapply frame_trans; [eapply frame_trans; [eapply frame_trans;
        [exact (value_frame FA)|exact FS]|exact (value_frame FB)]|exact (value_frame FO)]].
      unfold union,emptyRegion; tauto. }
    specialize (N out (Build_ValueFrame AllFrame (value_rax FO))).
    unfold fallbackBin,reloadBin in N; rewrite !List.length_app in N.
    cbn [List.length] in N.
    unfold reloadBin; rewrite List.length_app; cbn [List.length].
    replace (Datatypes.S (k+List.length ca)+List.length cb+(2+List.length (binCode op)))%nat
      with (k+(List.length ca+(1+(List.length cb+(2+List.length (binCode op))))))%nat by lia.
    exact N.
Qed.
Print Assumptions fallbackBin_correct.
End AguaLCompilerCompose.
