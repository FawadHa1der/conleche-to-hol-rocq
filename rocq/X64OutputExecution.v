(** Extend the checker decoder with the small set of scalar forms
    used only by the C output paths. The successful original execution
    is preserved exactly, including the undefined-bit stream. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64OutputExecution.

Inductive extra :=
| LeaRip (dst : reg) (disp : Z)
| TestSelf (r : reg)
| Zero32 (r : reg)
| And32 (r : reg) (imm : Z)
| Cmp32 (r : reg) (imm : Z)
| SignLoad (r : reg) (a : address)
| Imm32 (r : reg) (imm : Z).

(** Only REX.W with no extended registers is needed. The mode-zero
    encoding with r/m=5 denotes a signed displacement from the end
    of the instruction. Other memory operands use decodeRM. *)
Definition wide (opcode : Z) (xs : list byte) : option (extra * nat) :=
  match opcode, xs with
  | 141, b :: tail =>
    if (UB b <? 64) && (UB b mod 8 =? 5) then
      match regOf (middleField (UB b)), signedLE 4 tail with
      | Some r, Some delta => Some (LeaRip r delta,7%nat)
      | _,_ => None
      end
    else None
  | 133, _ =>
    match decodeRM 72 xs with
    | Some (r,Reg q,_) => if reg_eq_dec r q then Some (TestSelf r,3%nat) else None
    | _ => None
    end
  | 99, _ =>
    match decodeRM 72 xs with
    | Some (r,Mem a,n) => Some (SignLoad r a,(n+2)%nat)
    | _ => None
    end
  | _,_ => None
  end.

Definition narrow (opcode : Z) (xs : list byte) : option (extra * nat) :=
  match opcode with
  | 49 =>
    match decodeRM 0 xs with
    | Some (r,Reg q,_) => if reg_eq_dec r q then Some (Zero32 r,2%nat) else None
    | _ => None
    end
  | 131 =>
    match decodeRM 0 xs, signedLE 1 (skipn 1 xs) with
    | Some (RSP,Reg r,_),Some z => Some (And32 r z,3%nat)
    | Some (RDI,Reg r,_),Some z => Some (Cmp32 r z,3%nat)
    | _,_ => None
    end
  | op => if (184 <=? op) && (op <? 192) then
      match regOf (op-184), unsignedLE 4 xs with
      | Some r,Some z => Some (Imm32 r z,5%nat)
      | _,_ => None
      end
    else None
  end.

Definition decodeExtra (xs : list byte) : option (extra * nat) :=
  match xs with
  | [] => None
  | h :: tail =>
    if UB h =? 72 then
      match tail with [] => None | op :: more => wide (UB op) more end
    else narrow (UB h) tail
  end.

Definition lo32 v := v mod 4294967296.
Definition sign32 v := if v <? 2147483648 then v else v - 4294967296.
Definition flags32 v c a o :=
  Flags c (parity 8 v) a (v =? 0) (Z.testbit v 31) o.
Definition cmpFlags32 x y :=
  let v := lo32 (x-y) in
  flags32 v (x <? y) (x mod 16 <? y mod 16)
    (negb (sign32 v =? sign32 x - sign32 y)).
Definition narrowResult d r v af :=
  setReg (setFlags d (flags32 v false af false)) r (W v).

Definition runExtra d n op : effect state :=
  let done := fun d' => Done (State d' n) in
  match op with
  | LeaRip r delta => done (setReg d r (add n (W delta)))
  | TestSelf r => Undefined (fun af => done (setFlags d (fromResult (regs d r) false af false)))
  | Zero32 r => Undefined (fun af => done (narrowResult d r 0 af))
  | And32 r z =>
    let v := Z.land (lo32 (U (regs d r))) (lo32 z) in
    Undefined (fun af => done (narrowResult d r v af))
  | Cmp32 r z => done (setFlags d (cmpFlags32 (lo32 (U (regs d r))) (lo32 z)))
  | SignLoad r a => readMem 4 d (addr d a)
      (fun v d' => done (setReg d' r (W (sign32 (U v)))))
  | Imm32 r z => done (setReg d r (W (lo32 z)))
  end.

Definition outputExecute s :=
  let p := pc s in let d := machine s in let xs := currentBytes (dmem d) p 15 in
  match numericDecode p xs with
  | Some _ => numericExecute s
  | None =>
    match decodeExtra xs with
    | Some (op,width) => let n := offset p width in ExecAccess p n (runExtra d n op)
    | None => Invalid
    end
  end.

Lemma lift_step s bits result :
  choose (numericExecute s) bits = Some result ->
  choose (outputExecute s) bits = Some result.
Proof.
  unfold outputExecute. cbn beta iota zeta.
  destruct (numericDecode (pc s) (currentBytes (dmem (machine s)) (pc s) 15))
    as [decoded|] eqn:Decode.
  - exact (fun H => H).
  - unfold numericExecute. rewrite Decode. discriminate.
Qed.

Theorem lift_drive n : forall s bits result,
  drive numericExecute n s bits = Some result ->
  drive outputExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (numericExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

End X64OutputExecution.
Print Assumptions X64OutputExecution.lift_drive.
