(** Current-memory decoding for intern_nanon and the first nanon_find probe.
    All displacements use the actual instruction PC and width. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeBytes X64RomNamesBytes X64DecodeRM X64DecodeChecker X64SizedImage
  X64NumericExecution X64ExecutionBound X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  X64InternEntryBytes X64RomNameBytes X64InternNanonBytes X64NanonFindBytes
  X64ReaderNumericStep AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeBytes X64RomNamesBytes X64DecodeRM X64DecodeChecker X64SizedImage
  X64NumericExecution X64ExecutionBound X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  X64InternEntryBytes X64RomNameBytes X64InternNanonBytes X64NanonFindBytes
  X64ReaderNumericStep AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ProbeNumericBytes.
Local Opaque numericExecute.

Definition internNanonTick b s := execute (internNanonExecutable b (dmem (machine s))) s.
Definition InternNanonPath b := ReaderPath (internNanonTick b) b.
Definition intern_nanon_post_bits b := drive_post (internNanonTick b) (internNanonRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition InternNanonCode b i width op :=
  (i < 305)%nat /\ InternNanonEncoding b i width op /\
  ReaderCode (internNanonLabels b) (internNanonOffset b i) (internNanonPiece i width) width op.

Lemma paired_intern_nanon_step b n Q d i width op :
  InternNanonCode b i width op -> InternNanonImage b (dmem d) ->
  All (InternNanonPath b n Q)
    (interp (internNanonLabels b) (internNanonOffset b (i+width)) op d
      (fun t => Done (State t (internNanonOffset b (i+width)))) (fun a t => Done (State t a))) ->
  InternNanonPath b (Datatypes.S n) Q (State d (internNanonOffset b i)).
Proof.
  intros [I [Encoding Full]] Image Next.
  pose proof (intern_nanon_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply reader_step with (next := internNanonOffset b (i+width)) (op := op)
    (symbols := internNanonLabels b) (width := width) (xs := internNanonPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact Next].
  - intros [Low High]. unfold InReader. rewrite intern_nanon_address, U_W, Z.mod_small by lia. lia.
  - unfold internNanonOffset. apply offset_add.
  - unfold internNanonTick, execute, internNanonExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma intern_nanon_transferred b i width f name delta :
  internNanonTransfer b (internNanonOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (internNanonOffset b i) width) (W delta)) (internNanonLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold internNanonTransfer. intro H.
  exact (@eq_ind_r word (W (U (internNanonOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (internNanonLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (internNanonOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (internNanonOffset b i) width delta)).
Qed.

Lemma intern_nanon_code_0 b : InternNanonCode b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_0 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_3 b : InternNanonCode b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_3 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_7 b : InternNanonCode b 7 6 (Cmp (Reg RAX) (Imm 272)).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_7 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_13 b : InternNanonCode b 13 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_13 b)|].
  apply exact_code.
  exact (intern_nanon_transferred b 13 6 (JumpIf CB) "ca_exhausted" (-359225)
    (intern_nanon_transfer b 13 6 (JumpIf CB) "ca_exhausted" (-359225) eq_refl)).
Qed.

Lemma intern_nanon_code_19 b : InternNanonCode b 19 4 (Bin Sub (Reg RSP) (Imm 48)).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_19 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_23 b : InternNanonCode b 23 10 (Mov64 (Reg RAX) (Imm 14695981039346656037)).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_23 b)|].
  exact (seed_code (internNanonLabels b) (internNanonOffset b 23)).
Qed.

Lemma intern_nanon_code_33 b : InternNanonCode b 33 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RAX))).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_33 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_37 b : InternNanonCode b 37 7 (Mov64 (Reg RDI) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_37 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_44 b : InternNanonCode b 44 4 (Mov64 (Reg R8) (RM (Mem (slot RSP 0)))).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_44 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_48 b : InternNanonCode b 48 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_48 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma intern_nanon_code_52 b : InternNanonCode b 52 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_52 b)|].
  apply exact_code.
  exact (intern_nanon_transferred b 52 6 (JumpIf CB) "ca_exhausted" (-359264)
    (intern_nanon_transfer b 52 6 (JumpIf CB) "ca_exhausted" (-359264) eq_refl)).
Qed.

Lemma intern_nanon_code_58 b : InternNanonCode b 58 5 (Call "ca_f_nanon_find").
Proof.
  split; [lia|]. split; [exact (intern_nanon_op_58 b)|].
  apply exact_code.
  exact (intern_nanon_transferred b 58 5 Call "ca_f_nanon_find" 126674
    (intern_nanon_transfer b 58 5 Call "ca_f_nanon_find" 126674 eq_refl)).
Qed.

Definition nanonFindTick b s := execute (nanonFindExecutable b (dmem (machine s))) s.
Definition NanonFindPath b := ReaderPath (nanonFindTick b) b.
Definition nanon_find_post_bits b := drive_post (nanonFindTick b) (nanonFindRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition NanonFindCode b i width op :=
  (i < 351)%nat /\ NanonFindEncoding b i width op /\
  ReaderCode (nanonFindLabels b) (nanonFindOffset b i) (nanonFindPiece i width) width op.

Lemma paired_nanon_find_step b n Q d i width op :
  NanonFindCode b i width op -> NanonFindImage b (dmem d) ->
  All (NanonFindPath b n Q)
    (interp (nanonFindLabels b) (nanonFindOffset b (i+width)) op d
      (fun t => Done (State t (nanonFindOffset b (i+width)))) (fun a t => Done (State t a))) ->
  NanonFindPath b (Datatypes.S n) Q (State d (nanonFindOffset b i)).
Proof.
  intros [I [Encoding Full]] Image Next.
  pose proof (nanon_find_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply reader_step with (next := nanonFindOffset b (i+width)) (op := op)
    (symbols := nanonFindLabels b) (width := width) (xs := nanonFindPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact Next].
  - intros [Low High]. unfold InReader. rewrite nanon_find_address, U_W, Z.mod_small by lia. lia.
  - unfold nanonFindOffset. apply offset_add.
  - unfold nanonFindTick, execute, nanonFindExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma nanon_find_transferred b i width f name delta :
  nanonFindTransfer b (nanonFindOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (nanonFindOffset b i) width) (W delta)) (nanonFindLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold nanonFindTransfer. intro H.
  exact (@eq_ind_r word (W (U (nanonFindOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (nanonFindLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (nanonFindOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (nanonFindOffset b i) width delta)).
Qed.

Lemma nanon_find_code_0 b : NanonFindCode b 0 4 (Bin Sub (Reg RSP) (Imm 88)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_0 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_4 b : NanonFindCode b 4 3 (Mov64 (Reg RSI) (RM (Reg RDI))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_4 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_7 b : NanonFindCode b 7 4 (Bin And (Reg RSI) (Imm 1)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_7 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_11 b : NanonFindCode b 11 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_11 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_15 b : NanonFindCode b 15 7 (Mov64 (Reg R12) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_15 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_22 b : NanonFindCode b 22 8 (Mov64 (Reg R10) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_22 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_30 b : NanonFindCode b 30 3 (Mov64 (Reg R10) (RM (Mem (slot R10 0)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_30 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_33 b : NanonFindCode b 33 4 (Bin Add (Reg R10) (Imm 8)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_33 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_37 b : NanonFindCode b 37 8 (Mov64 (Reg R11) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_37 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_45 b : NanonFindCode b 45 4 (Mov64 (Reg R11) (RM (Mem (slot R11 8)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_45 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_49 b : NanonFindCode b 49 4 (Lea RAX (slot R11 2)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_49 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_53 b : NanonFindCode b 53 5 (Mov64 (Mem (slot RSP 64)) (RM (Reg RAX))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_53 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_58 b : NanonFindCode b 58 7 (Mov64 (Reg R9) (RM (Mem (slot R15 43568)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_58 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_65 b : NanonFindCode b 65 5 (IMul R9 (RM (Mem (slot RSP 0)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_65 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_70 b : NanonFindCode b 70 10 (Mov64 (Reg RAX) (Imm 11400714819323198485)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_70 b)|].
  exact (factor_ax_code (nanonFindLabels b) (nanonFindOffset b 70)).
Qed.

Lemma nanon_find_code_80 b : NanonFindCode b 80 4 (IMul RAX (RM (Reg R8))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_80 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_84 b : NanonFindCode b 84 10 (Mov64 (Reg R13) (Imm 11400714819323198485)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_84 b)|].
  exact (factor_r13_code (nanonFindLabels b) (nanonFindOffset b 84)).
Qed.

Lemma nanon_find_code_94 b : NanonFindCode b 94 4 (IMul R13 (RM (Reg R8))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_94 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_98 b : NanonFindCode b 98 4 (Shift Shr (Reg R13) (CImm 32)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_98 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_102 b : NanonFindCode b 102 3 (Bin Xor (Reg RAX) (RM (Reg R13))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_102 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_105 b : NanonFindCode b 105 3 (Mov64 (Reg R13) (RM (Reg R10))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_105 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_108 b : NanonFindCode b 108 3 (Mul (Reg R13)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_108 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_111 b : NanonFindCode b 111 3 (Mov64 (Reg R13) (RM (Reg RDX))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_111 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_114 b : NanonFindCode b 114 7 (Mov64 (Reg RDI) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_114 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_121 b : NanonFindCode b 121 3 (Cmp (Reg R12) (RM (Reg R10))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_121 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_124 b : NanonFindCode b 124 6 (JumpIf CAE ".Lca_nanon_find_221X").
Proof.
  split; [lia|]. split; [exact (nanon_find_op_124 b)|].
  apply exact_code.
  exact (nanon_find_transferred b 124 6 (JumpIf CAE) ".Lca_nanon_find_221X" 183
    (nanon_find_local b 124 6 (JumpIf CAE) ".Lca_nanon_find_221X" 183 313 eq_refl eq_refl)).
Qed.

Lemma nanon_find_code_130 b : NanonFindCode b 130 3 (Mov64 (Reg R11) (RM (Reg R13))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_130 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_133 b : NanonFindCode b 133 3 (Shift Shl (Reg R11) (CImm 1)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_133 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_136 b : NanonFindCode b 136 5 (Bin Add (Reg R11) (RM (Mem (slot RSP 64)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_136 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_141 b : NanonFindCode b 141 8 (Cmp (Reg R11) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2016)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_141 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_149 b : NanonFindCode b 149 6 (JumpIf CAE "ca_error").
Proof.
  split; [lia|]. split; [exact (nanon_find_op_149 b)|].
  apply exact_code.
  exact (nanon_find_transferred b 149 6 (JumpIf CAE) "ca_error" (-486089)
    (nanon_find_transfer b 149 6 (JumpIf CAE) "ca_error" (-486089) eq_refl)).
Qed.

Lemma nanon_find_code_155 b : NanonFindCode b 155 8 (Mov64 (Reg RBX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_155 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_163 b : NanonFindCode b 163 4 (Mov64 (Reg RBX) (RM (Mem (Addr RBX (Some (R11,Sc8)) 0)))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_163 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_167 b : NanonFindCode b 167 3 (Cmp (Reg RBX) (RM (Reg R9))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_167 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_170 b : NanonFindCode b 170 2 (JumpIf CA ".Lca_nanon_find_22161221E").
Proof.
  split; [lia|]. split; [exact (nanon_find_op_170 b)|].
  apply exact_code.
  exact (nanon_find_transferred b 170 2 (JumpIf CA) ".Lca_nanon_find_22161221E" 27
    (nanon_find_local b 170 2 (JumpIf CA) ".Lca_nanon_find_22161221E" 27 199 eq_refl eq_refl)).
Qed.

Lemma nanon_find_code_172 b : NanonFindCode b 172 7 (Mov64 (Reg RDI) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_172 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_179 b : NanonFindCode b 179 3 (Mov64 (Reg R8) (RM (Reg R13))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_179 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_182 b : NanonFindCode b 182 3 (Mov64 (Reg R9) (RM (Reg R12))).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_182 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_185 b : NanonFindCode b 185 7 (Mov64 (Reg RAX) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_185 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_192 b : NanonFindCode b 192 5 (Jump ".Lca_nanon_find_0R").
Proof.
  split; [lia|]. split; [exact (nanon_find_op_192 b)|].
  apply exact_code.
  exact (nanon_find_transferred b 192 5 Jump ".Lca_nanon_find_0R" 149
    (nanon_find_local b 192 5 Jump ".Lca_nanon_find_0R" 149 346 eq_refl eq_refl)).
Qed.

Lemma nanon_find_code_346 b : NanonFindCode b 346 4 (Bin Add (Reg RSP) (Imm 88)).
Proof.
  split; [lia|]. split; [exact (nanon_find_op_346 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma nanon_find_code_350 b : NanonFindCode b 350 1 Ret.
Proof.
  split; [lia|]. split; [exact (nanon_find_op_350 b)|].
  apply exact_code. reflexivity.
Qed.

End X64ProbeNumericBytes.
