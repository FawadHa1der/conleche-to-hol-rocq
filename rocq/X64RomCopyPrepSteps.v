(** Source and destination pointer preparation. The two shifts may
    choose AF and OF freely. Each new pointer is tied to its descriptor. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CheckAPinBytes
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64PresizeGroups
  X64RomBlock X64RomBlockOps X64NanonResumeNumeric X64RomCopyPrepBytes AguaLCompilerLeaf.
Import X64Words X64 X64Proofs X64Memory X64CheckAPinBytes
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64PresizeGroups
  X64RomBlock X64RomBlockOps X64NanonResumeNumeric X64RomCopyPrepBytes AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCopyPrepSteps.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque resume X64.store load.

Definition zeroed d r f := setReg (setFlags d f) r (W 0).
Definition addReg d dst src :=
  let x := regs d src in let y := regs d dst in let v := add x y in
  setReg (setFlags d (addFlags x y v)) dst v.

Lemma shl3_zero {c b i n Q r} d :
  BlockRow c b i 4 (W 0) (Shift Shl (Reg r) (CImm 3)) ->
  BlockImage c b (dmem d) -> regs d r = W 0 ->
  (forall f, resume n Q (State (zeroed d r f) (romNameOffset b (i+4)))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Code Zero Next. eapply (block_step d Row Code).
  cbn [interp]. rewrite readReg64, Zero.
  assert (Count : shiftCount d (CImm 3) = 3) by reflexivity.
  rewrite Count. change (3 =? 0) with false. change (3 =? 1) with false.
  cbn [All]. intros aux overflow. rewrite writeReg64.
  exact (Next (fromResult (W 0) false aux overflow)).
Qed.

Lemma add_register {c b i n Q dst src} d :
  BlockRow c b i 3 (W 0) (Bin Add (Reg dst) (RM (Reg src))) ->
  BlockImage c b (dmem d) ->
  resume n Q (State (addReg d dst src) (romNameOffset b (i+3))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Code Next. eapply (block_step d Row Code).
  cbn [interp readOp]. rewrite readReg64, readReg64, writeReg64. exact Next.
Qed.

Lemma move_register {c b i n Q dst src} d :
  BlockRow c b i 3 (W 0) (Mov64 (Reg dst) (RM (Reg src))) ->
  BlockImage c b (dmem d) ->
  resume n Q (State (setReg d dst (regs d src)) (romNameOffset b (i+3))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Code Next. eapply (block_step d Row Code).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Definition srcSum d base := addReg (setReg (setReg d RCX base) RAX (W 10)) RAX RCX.
Definition srcReady d base := setReg (srcSum d base) RCX (offset base 10).

Lemma source_pointer b d base n Q :
  BlockImage prepBlock b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 24)) = Some (U base) -> NameSlot d 6 (W 10) ->
  (forall e, Unchanged d e -> regs e RDI = regs d RDI -> regs e RCX = offset base 10 ->
    resume n Q (State e (romNameOffset b 638))) ->
  resume (4+n) Q (State d (romNameOffset b 623)).
Proof.
  intros Code Read Start Next.
  eapply (get_mem d base (op_623 b) Code Read).
  eapply (get_slot (setReg d RCX base) (W 10) (op_627 b) Code Start).
  eapply (add_register (setReg (setReg d RCX base) RAX (W 10)) (op_632 b) Code).
  eapply (move_register (srcSum d base) (op_635 b) Code).
  exact (Next (srcReady d base) ltac:(constructor; reflexivity) eq_refl eq_refl).
Qed.

Lemma tier_pointer b d n Q :
  BlockImage prepBlock b (dmem d) -> NameSlot d 10 (W 0) ->
  (forall e, Unchanged d e -> regs e RDI = regs d RDI -> regs e RCX = regs d RCX ->
    regs e RDX = regs e R15 -> resume n Q (State e (romNameOffset b 654))) ->
  resume (4+n) Q (State d (romNameOffset b 638)).
Proof.
  intros Code Tier Next. pose (a := setReg d RDX (W 0)).
  eapply (get_slot d (W 0) (op_638 b) Code Tier).
  eapply (block_step a (op_643 b) Code). cbn [interp].
  rewrite readReg64. cbn [readOp All]. intro aux. rewrite writeReg64. cbn [All].
  pose (t := zeroed a RDX (fromResult (W 0) false aux false)).
  eapply (shl3_zero t (op_647 b) Code eq_refl). intro f.
  pose (s := zeroed t RDX f).
  eapply (add_register s (op_651 b) Code).
  exact (Next (addReg s RDX R15) ltac:(constructor; reflexivity)
    eq_refl eq_refl (add_zero (regs d R15))).
Qed.


Lemma dest_pointer b d base (Q : state -> Prop) :
  BlockImage prepBlock b (dmem d) ->
  load 8 (dmem d) (addr d (slot RDX 32)) = Some (U base) -> NameSlot d 11 (W 0) ->
  (forall e, Unchanged d e -> regs e RDI = regs d RDI -> regs e RCX = regs d RCX ->
    regs e RDX = base -> regs e RAX = base -> Q (State e (romNameOffset b 707))) ->
  resume 5 Q (State d (romNameOffset b 688)).
Proof.
  intros Code Read Pos Next.
  eapply (get_mem d base (op_688 b) Code Read).
  eapply (get_slot (setReg d RDX base) (W 0) (op_692 b) Code Pos).
  pose (a := setReg (setReg d RDX base) RAX (W 0)).
  eapply (shl3_zero a (op_697 b) Code eq_refl). intro f.
  pose (t := zeroed a RAX f). pose (z := addReg t RAX RDX).
  eapply (add_register t (op_701 b) Code).
  eapply (move_register z (op_704 b) Code).
  exact (done Q _ (Next (setReg z RDX (regs z RAX))
    ltac:(constructor; reflexivity) eq_refl eq_refl (add_zero base) (add_zero base))).
Qed.

End X64RomCopyPrepSteps.
