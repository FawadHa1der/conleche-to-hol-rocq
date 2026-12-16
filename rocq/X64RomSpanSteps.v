(** Select [10,12) from the tag-one prefix and enter the character loop.
    Each row below consumes a tick. The JAE at +337 is the only taken
    branch, so neither unconditional jump consumes a tick. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomBlock X64RomBlockOps
  X64RomBlockFrame X64RomSpanBytes X64NanonResumeNumeric AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomBlock X64RomBlockOps
  X64RomBlockFrame X64RomSpanBytes X64NanonResumeNumeric AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSpanSteps.
Local Opaque load.

Definition advance d := addAcc (setReg d RAX (W 2)) (W 8).
Definition putStart d := pinWrite (advance d) 48 (W 10).
Definition getSize d := setReg (putStart d) RAX (W 2).
Definition putSize d := pinWrite (getSize d) 56 (W 2).
Definition spanEnd d := addAcc (setReg d RAX (W 10)) (W 2).
Definition testedEnd d limit := cmpAcc (spanEnd d) limit.
Definition testedWrap d limit := cmpAcc (spanEnd (testedEnd d limit)) (W 10).
Definition checkedEnd d limit := spanEnd (testedWrap d limit).
Definition putEnd d limit := pinWrite (checkedEnd d limit) 96 (W 12).
Definition atLimit d limit := setReg (setReg d RDX limit) RAX (W 12).
Definition testedLimit d limit := cmpAcc (atLimit d limit) limit.
Definition ordered d limit := cmpAcc (setReg (testedLimit d limit) RAX (W 10)) (W 12).
Definition scanEntry d limit base := cmpAcc (setReg (ordered d limit) RCX base) (W 12).

Lemma prepare_steps b d n Q :
  BlockImage span b (dmem d) -> NameSlot d 3 (W 2) ->
  OwnedSlot (advance d) 6 ->
  BlockImage span b (dmem (putStart d)) -> NameSlot (putStart d) 4 (W 2) ->
  OwnedSlot (getSize d) 7 ->
  resume n Q (State (putSize d) (romNameOffset b 303)) ->
  resume (5+n) Q (State d (romNameOffset b 279)).
Proof.
  intros Code Cursor Own6 Code6 Size Own7 Next.
  eapply (get_slot d (W 2) (op_279 b) Code Cursor).
  eapply (sum_imm (setReg d RAX (W 2)) (op_284 b) Code).
  eapply (set_slot (advance d) (W 10) (op_288 b) Code eq_refl Own6).
  eapply (get_slot (putStart d) (W 2) (op_293 b) Code6 Size).
  exact (set_slot (getSize d) (W 2) (op_298 b) Code6 eq_refl Own7 Next).
Qed.

Lemma span_fits limit : 12 <= U limit ->
  test CA (subFlags (W 12) limit (sub (W 12) limit)) = false.
Proof. intro Fit. apply not_above. exact Fit. Qed.

Lemma bound_steps b d limit n Q :
  BlockImage span b (dmem d) -> NameSlot d 6 (W 10) -> NameSlot d 7 (W 2) ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U limit) -> 12 <= U limit ->
  OwnedSlot (checkedEnd d limit) 12 ->
  resume n Q (State (putEnd d limit) (romNameOffset b 364)) ->
  resume (11+n) Q (State d (romNameOffset b 303)).
Proof.
  intros Code Start Size Length Fit Own12 Next.
  pose (t := testedEnd d limit). pose (u := testedWrap d limit).
  eapply (get_slot d (W 10) (op_303 b) Code Start).
  eapply (sum_slot (setReg d RAX (W 10)) (W 2) (op_308 b) Code Size).
  eapply (cmp_mem (spanEnd d) limit (op_313 b) Code Length).
  eapply (fall t (op_320 b) Code (span_fits limit Fit)).
  eapply (get_slot t (W 10) (op_322 b) Code Start).
  eapply (sum_slot (setReg t RAX (W 10)) (W 2) (op_327 b) Code Size).
  eapply (cmp_slot (spanEnd t) (W 10) (op_332 b) Code Start).
  eapply (take u (op_337 b) Code eq_refl).
  eapply (get_slot u (W 10) (op_349 b) Code Start).
  eapply (sum_slot (setReg u RAX (W 10)) (W 2) (op_354 b) Code Size).
  exact (set_slot (checkedEnd d limit) (W 12) (op_359 b) Code eq_refl Own12 Next).
Qed.

Lemma scan_steps b d limit base :
  BlockImage span b (dmem d) -> NameSlot d 6 (W 10) -> NameSlot d 12 (W 12) ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U limit) -> 12 <= U limit ->
  load 8 (dmem d) (addr d (slot R15 24)) = Some (U base) ->
  resume 10 (fun s => s = State (scanEntry d limit base) (romNameOffset b 412))
    (State d (romNameOffset b 364)).
Proof.
  intros Code Start EndWord Length Fit Base.
  pose (t := testedLimit d limit). pose (u := ordered d limit).
  eapply (get_mem d limit (op_364 b) Code Length).
  eapply (get_slot (setReg d RDX limit) (W 12) (op_371 b) Code EndWord).
  eapply (cmp_reg (atLimit d limit) (op_376 b) Code).
  eapply (fall t (op_379 b) Code (span_fits limit Fit)).
  eapply (get_slot t (W 10) (op_385 b) Code Start).
  eapply (cmp_slot (setReg t RAX (W 10)) (W 12) (op_390 b) Code EndWord).
  eapply (fall u (op_395 b) Code eq_refl).
  eapply (get_mem u base (op_401 b) Code Base).
  eapply (cmp_slot (setReg u RCX base) (W 12) (op_405 b) Code EndWord).
  eapply (fall (scanEntry d limit base) (op_410 b) Code eq_refl). reflexivity.
Qed.

End X64RomSpanSteps.
