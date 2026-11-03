(** Concrete ROM read lowering and the source-length/base instructions shared
    by ROM loads, eight-byte loads, copies and scans. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerLoad AguaLCompilerRead AguaLCompilerCompose
  AguaLArrayMemory AguaLHeapView AguaLCompileExpr.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLCompilerLoad AguaLCompilerRead AguaLCompilerCompose
  AguaLArrayMemory AguaLHeapView AguaLCompileExpr.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLRomRead.
Definition romReadCode ctx xs := [
  Instruction (Cmp (Reg RAX) (Imm (Z.of_nat (List.length xs))));jcc CAE "ca_error";
  Instruction (Lea RCX (slot R15 (romOffset ctx xs)));
  Instruction (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0))].
Theorem rom_read_refines p (h : Host p) k ctx xs d value Q :
  RomFacts ctx d xs -> AguaL.ldc xs (regs d RAX)=AguaL.Ok value ->
  Segment p k (romReadCode ctx xs) ->
  Eventually (hostExecutable h) Q (State
    (loaded64 d (Z.of_nat (List.length xs)) (descriptor d (romOffset ctx xs)) value)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros [Fit Data] Eval Code N; unfold AguaL.ldc,AguaL.mapResult,AguaL.checked in Eval.
  destruct (AguaL.getZ xs (U (regs d RAX))) as [b|] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval; inversion Eval; subst value.
  pose proof (@getZ_bound byte _ _ _ E) as Bound.
  unfold romReadCode in Code; eapply ev_cmpRI; [eapply segment_instruction; exact Code|].
  change (Eventually (hostExecutable h) Q (State (lengthCompared d (Z.of_nat (List.length xs))) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail Code)|].
  cbn [machine]; rewrite length_check_in_bounds by lia.
  eapply ev_lea; [eapply segment_instruction; exact (segment_tail (segment_tail Code))|].
  eapply ev_movZX8 with (z:=UB b); [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail Code)))| |].
  - cbn [machine dmem setReg].
    change (load 1 (dmem d)
      (addr (setReg (lengthCompared d (Z.of_nat (List.length xs))) RCX (descriptor d (romOffset ctx xs))) (readAddr Read8))=Some (UB b)).
    rewrite indexed_read_address.
    change (load 1 (dmem d) (W (U (descriptor d (romOffset ctx xs))+1*U (regs d RAX)+0))=Some (UB b)).
    rewrite Z.mul_1_l,Z.add_0_r; eapply byte_array_read; eauto.
  - exact N.
Qed.
Definition sourceLength l s := Z.of_nat (List.length (AguaL.src8 (AguaL.heap l) s)).
Definition sourceBaseWord ctx w d s := match s with
  | AguaL.ArrBytes a=>byteBase w a | AguaL.RomBytes xs=>descriptor d (romOffset ctx xs) end.
Lemma source_parts ctx w l d s : SourceFacts ctx w l d s ->
  sourceLength l s<wordModulus /\ BytesAt (dmem d) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord ctx w d s).
Proof.
  destruct s; cbn [SourceFacts sourceLength sourceBaseWord AguaL.src8];
    [intros [Fit Len Base Data]; auto|auto].
Qed.
Theorem srcLen_correct ctx w l d s : SourceFacts ctx w l d s ->
  Triple [srcLen ctx RDX s] (fun t=>t=d) (fun t=>t=setReg d RDX (W (sourceLength l s))).
Proof.
  intros Facts p h k t Q Code E N; subst t; destruct s.
  - eapply ev_movRM; [eapply segment_instruction; exact Code|apply (byteLengthReads Facts)|].
    replace (Datatypes.S k) with (k+1)%nat by lia; apply N; reflexivity.
  - eapply ev_movRI; [eapply segment_instruction; exact Code|].
    rewrite word_signed_roundtrip; replace (Datatypes.S k) with (k+1)%nat by lia; apply N; reflexivity.
Qed.
Theorem srcBase_correct ctx w l d s : SourceFacts ctx w l d s ->
  Triple [srcBase ctx s] (fun t=>t=d) (fun t=>t=setReg d RCX (sourceBaseWord ctx w d s)).
Proof.
  intros Facts p h k t Q Code E N; subst t; destruct s.
  - eapply ev_movRM; [eapply segment_instruction; exact Code|apply (byteBaseReads Facts)|].
    rewrite W_U; replace (Datatypes.S k) with (k+1)%nat by lia; apply N; reflexivity.
  - eapply ev_lea; [eapply segment_instruction; exact Code|].
    replace (Datatypes.S k) with (k+1)%nat by lia; apply N; reflexivity.
Qed.
Lemma sourceBase_frame ctx w d t s A : Frame A d t -> sourceBaseWord ctx w t s=sourceBaseWord ctx w d s.
Proof. intro F; destruct s; [reflexivity|apply (descriptor_frame (A:=A)),F]. Qed.
Lemma sourceSafe_empty ctx w l d s : SourceSafe ctx w l d s emptyRegion.
Proof.
  destruct s; unfold SourceSafe,ByteSafe,RomSafe,wordSafe,bytesSafe,emptyRegion; firstorder.
Qed.
Theorem sourceFacts_empty_frame ctx w l d t s : SourceFacts ctx w l d s -> Frame emptyRegion d t ->
  SourceFacts ctx w l t s.
Proof. intros F R; eapply sourceFacts_frame; [exact F|apply sourceSafe_empty|exact R]. Qed.
Print Assumptions rom_read_refines.
Print Assumptions srcBase_correct.
End AguaLRomRead.
