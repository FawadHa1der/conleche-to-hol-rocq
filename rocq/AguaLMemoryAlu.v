(** Actual read/modify/write arithmetic on stack-resident locals. This proves
    aluDirect for memory destinations against byte-memory instruction
    semantics, including every possible undefined flag result. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64MemoryFrames X64Layout X64Hoare
  X64Frames X64FullFrame X64CompilerBin X64StoreValues AguaLOperands AguaLCompilerDirect AguaLWordStorePrimitive.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64MemoryFrames X64Layout X64Hoare
  X64Frames X64FullFrame X64CompilerBin X64StoreValues AguaLOperands AguaLCompilerDirect AguaLWordStorePrimitive.
Set Implicit Arguments.
Module AguaLMemoryAlu.
Lemma readMem_word A d a v (next : word -> data -> effect A) Q :
  load 8 (dmem d) a=Some (U v) -> All Q (next v d) -> All Q (readMem 8 d a next).
Proof. intros Load Next; apply readMem_wp; exists (U v); split; [exact Load|rewrite W_U; exact Next]. Qed.
Lemma word_store_flags d flags a v :
  WordStoreResult (fun _=>False) d (addr d a) v (storedValue 8 (setFlags d flags) a v).
Proof.
  constructor; [constructor; [reflexivity| |reflexivity]|reflexivity].
  intros q Not; apply store_outside; intros j J Eq; apply Not; exists j; auto.
Qed.
Lemma writeMem_flags A d flags a v old (next : data -> effect A) Q :
  load 8 (dmem d) (addr d a)=Some old -> All Q (next (storedValue 8 (setFlags d flags) a v)) ->
  All Q (writeMem 8 (setFlags d flags) (addr d a) v next).
Proof. intros Owned Next; apply writeMem_wp; split; [exists old; exact Owned|exact Next]. Qed.
Theorem aluDirect_memory_interp A op a o instr d left right labels pc (next : data -> effect A) jump Q :
  aluDirect op (Mem a) o=Some instr -> load 8 (dmem d) (addr d a)=Some (U left) -> operandValue d o=Some right ->
  (forall t,WordStoreResult (fun _=>False) d (addr d a) (evalBin op left right) t -> All Q (next t)) ->
  All Q (interp labels pc instr d next jump).
Proof.
  intros Code Left Right Next; destruct op; cbn [aluDirect] in Code; try discriminate;
    inversion Code; subst instr; cbn [interp].
  - eapply readOp_value; [exact Right|]; cbn [readRM]; eapply readMem_word; [exact Left|].
    cbn [writeRM]; eapply writeMem_flags with (d:=d) (a:=a); [exact Left|]. apply Next.
    cbn [evalBin]; rewrite add_comm; apply word_store_flags.
  - eapply readOp_value; [exact Right|]; cbn [readRM]; eapply readMem_word; [exact Left|].
    cbn [writeRM]; eapply writeMem_flags with (d:=d) (a:=a); [exact Left|]. apply Next,word_store_flags.
  - cbn [readRM]; eapply readMem_word; [exact Left|]; eapply readOp_value; [exact Right|]; cbn [All]; intro af.
    cbn [writeRM]; eapply writeMem_flags with (d:=d) (a:=a); [exact Left|]. apply Next,word_store_flags.
  - cbn [readRM]; eapply readMem_word; [exact Left|]; eapply readOp_value; [exact Right|]; cbn [All]; intro af.
    cbn [writeRM]; eapply writeMem_flags with (d:=d) (a:=a); [exact Left|]. apply Next,word_store_flags.
  - cbn [readRM]; eapply readMem_word; [exact Left|]; eapply readOp_value; [exact Right|]; cbn [All]; intro af.
    cbn [writeRM]; eapply writeMem_flags with (d:=d) (a:=a); [exact Left|]. apply Next,word_store_flags.
Qed.
Theorem aluDirect_memory_correct op a o instr d left right :
  aluDirect op (Mem a) o=Some instr -> load 8 (dmem d) (addr d a)=Some (U left) -> operandValue d o=Some right ->
  Triple [Instruction instr] (fun t=>t=d)
    (fun t=>WordStoreResult (fun _=>False) d (addr d a) (evalBin op left right) t).
Proof.
  intros Code Left Right p h k t K Segment Eq Done; subst t; eapply ev_instruction;
    [eapply segment_instruction; exact Segment|].
  eapply aluDirect_memory_interp; [exact Code|exact Left|exact Right|].
  intros out Result; cbn [All]; replace (Datatypes.S k) with (k+1)%nat by lia; apply Done,Result.
Qed.
Print Assumptions aluDirect_memory_correct.
End AguaLMemoryAlu.
