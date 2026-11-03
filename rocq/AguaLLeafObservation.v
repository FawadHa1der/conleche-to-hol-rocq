(** Finite observations of source leaves. Unlike an assertion about all locals
    or all table identifiers, Ready names only the operand actually read. Its
    preservation therefore composes with disjoint temporary-stack writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Memory X64Frames AguaL AguaLCompilerLeaf AguaLOperands.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Memory
  X64Frames AguaLCompilerLeaf AguaLOperands.
Set Implicit Arguments.
Module AguaLLeafObservation.
Definition leafOperand ctx e := match e with
  | AguaL.Const w=>Some (Imm (S w)) | _=>simpleOp ctx e end.
Definition Ready ctx e d v := exists o,leafOperand ctx e=Some o /\ operandValue d o=Some v.
Lemma loadInto_operand ctx dst e :
  loadInto ctx dst e=option_map (fun o=>[Instruction (Mov64 (Reg dst) o)]) (leafOperand ctx e).
Proof. destruct e; reflexivity. Qed.
Lemma simpleOp_operand ctx e o : simpleOp ctx e=Some o -> leafOperand ctx e=Some o.
Proof.
  destruct e; cbn [simpleOp leafOperand]; try (intro H; exact H).
  destruct (fitsImm32 w); [intro H; exact H|discriminate].
Qed.
Lemma simpleOp_ready ctx e o d v : Ready ctx e d v -> simpleOp ctx e=Some o -> operandValue d o=Some v.
Proof.
  intros [o' [L V]] O; apply simpleOp_operand in O. rewrite L in O; injection O as E; subst; exact V.
Qed.
Lemma const_ready ctx w d v : Ready ctx (AguaL.Const w) d v -> v=w.
Proof.
  intros [o [L V]]; cbn [leafOperand] in L; inversion L; subst o.
  cbn [operandValue] in V; rewrite word_signed_roundtrip in V; now inversion V.
Qed.
Theorem loadInto_ready_correct ctx dst e code d v :
  loadInto ctx dst e=Some code -> Ready ctx e d v ->
  Triple code (fun t=>t=d) (fun t=>t=setReg d dst v).
Proof.
  rewrite loadInto_operand; intros C [o [L V]]; rewrite L in C; cbn [option_map] in C.
  inversion C; subst code. intros p h k s K H E N; subst s.
  eapply ev_instruction; [eapply segment_instruction; exact H|]. cbn [interp].
  eapply readOp_value; [exact V|]. rewrite writeReg64; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia. apply N; reflexivity.
Qed.
Definition AddressStable a := ~scratch (base a) /\
  match index a with None=>True | Some (r,_)=>~scratch r end.
Definition Protected A d o := match o with
  | Imm _=>True | RM (Reg r)=>~scratch r
  | RM (Mem a)=>AddressStable a /\ forall i,(i<8)%nat -> ~A (offset (addr d a) i) end.
Lemma addr_stable A d t a : Frame A d t -> AddressStable a -> addr t a=addr d a.
Proof.
  intros F [B I]; unfold addr; rewrite (frame_regs F B).
  destruct (index a) as [[r sc]|]; [rewrite (frame_regs F I)|]; reflexivity.
Qed.
Theorem operand_frame A d t o : Frame A d t -> Protected A d o -> operandValue t o=operandValue d o.
Proof.
  intros F P; destruct o as [[r|a]|z]; cbn [operandValue Protected] in *; try reflexivity.
  - now rewrite (frame_regs F P).
  - destruct P as [Stable D]. rewrite (addr_stable F Stable).
    rewrite (@frame_load A d t (addr d a) 8 F D); reflexivity.
Qed.
Theorem ready_frame ctx e d t v A : Ready ctx e d v -> Frame A d t ->
  (forall o,leafOperand ctx e=Some o -> Protected A d o) -> Ready ctx e t v.
Proof.
  intros [o [L V]] F P; exists o; split; [exact L|]. rewrite (operand_frame o F (P _ L)); exact V.
Qed.
Print Assumptions ready_frame.
End AguaLLeafObservation.
