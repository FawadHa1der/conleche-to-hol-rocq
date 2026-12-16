(** Scalar instruction forms from main's regular-file check. Reject all
    AH..BH encodings here: the unprefixed byte operands are AL..BL only.
    Existing successful argvExecute traces retain their exact bit stream. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64DecodeRM
  X64DecodeChecker X64NumericDecode X64ExecutionBound X64PrintGuard X64OutputExecution
  X64OutputSteps X64CallerExecution X64PLTExecution X64MainAdvance X64MainTest32 X64MainDec32.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64DecodeRM X64DecodeChecker
  X64NumericDecode X64ExecutionBound X64PrintGuard X64OutputExecution X64OutputSteps
  X64CallerExecution X64PLTExecution X64MainAdvance X64MainTest32 X64MainDec32.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainMapDecode.

Inductive scalar :=
| AndMem32 (r : reg) (a : address)
| CmpAcc (imm : Z)
| SetByte (cc : condition) (dst : reg)
| AndByte (dst src : reg)
| CmpByte (dst : reg) (imm : Z)
| ScalarExtra (op : extra).

Definition byteReg r :=
  match r with RAX | RCX | RDX | RBX => true | _ => false end.

Definition decodeScalar (xs : list byte) : option (scalar * nat) :=
  match xs with
  | [] => None
  | op :: args =>
    match UB op, args with
    | 35, _ =>
      match decodeRM 0 args with
      | Some (r,Mem a,n) => Some (AndMem32 r a,(1+n)%nat)
      | _ => None
      end
    | 61, _ => option_map (fun v => (CmpAcc v,5%nat)) (unsignedLE 4 args)
    | 15, second :: tail =>
      match decodeCondition (UB second - 144), decodeRM 0 tail with
      | Some c, Some (RAX,Reg r,1%nat) =>
        if byteReg r then Some (SetByte c r,3%nat) else None
      | _,_ => None
      end
    | 32, _ =>
      match decodeRM 0 args with
      | Some (src,Reg dst,1%nat) =>
        if byteReg src && byteReg dst then Some (AndByte dst src,2%nat) else None
      | _ => None
      end
    | 128, _ :: imm :: _ =>
      match decodeRM 0 args with
      | Some (RDI,Reg dst,1%nat) =>
        if byteReg dst then Some (CmpByte dst (UB imm),3%nat) else None
      | _ => None
      end
    | 77, second :: tail =>
      match decodeRM 77 tail with
      | Some (r,Reg q,1%nat) =>
        if UB second =? 133 then
          if reg_eq_dec r q then Some (ScalarExtra (TestSelf r),3%nat) else None
        else None
      | _ => None
      end
    | 69, second :: tail =>
      match decodeRM 69 tail with
      | Some (r,Reg q,1%nat) =>
        if UB second =? 49 then
          if reg_eq_dec r q then Some (ScalarExtra (Zero32 r),3%nat) else None
        else None
      | _ => None
      end
    | _,_ => None
    end
  end.

Definition loByte d r := U (regs d r) mod 256.
Definition putLow d r x :=
  setReg d r (W (x mod 256 + U (regs d r) / 256 * 256)).
Definition signedByte x := if x <? 128 then x else x-256.
Definition flags8 v c a o := Flags c (parity 8 v) a (v =? 0) (Z.testbit v 7) o.
Definition cmpFlags8 x y :=
  let v := (x-y) mod 256 in
  flags8 v (x <? y) (x mod 16 <? y mod 16)
    (negb (signedByte v =? signedByte x - signedByte y)).
Definition setCondition d c r := putLow d r (Z.b2z (test c (status d))).
Definition andBytes d r q af :=
  let v := Z.land (loByte d r) (loByte d q) in
  putLow (setFlags d (flags8 v false af false)) r v.
Definition cmpLow d r y := setFlags d (cmpFlags8 (loByte d r) y).
Definition andMemory d r x af :=
  narrowResult d r (Z.land (low d r) (lo32 (U x))) af.
Definition cmpAccumulator d z := setFlags d (cmpFlags32 (low d RAX) z).

Definition runScalar d n op : effect state :=
  let done := fun d' => Done (State d' n) in
  match op with
  | AndMem32 r a => readMem 4 d (addr d a)
      (fun x t => Undefined (fun af => done (andMemory t r x af)))
  | CmpAcc z => done (cmpAccumulator d z)
  | SetByte c r => done (setCondition d c r)
  | AndByte r q => Undefined (fun af => done (andBytes d r q af))
  | CmpByte r y => done (cmpLow d r y)
  | ScalarExtra old => runExtra d n old
  end.

Definition mapExecute s :=
  match argvExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match decodeScalar (currentBytes (dmem d) p 15) with
    | Some (op,len) => let n := offset p len in ExecAccess p n (runScalar d n op)
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_argv_step s bits result :
  choose (argvExecute s) bits = Some result ->
  choose (mapExecute s) bits = Some result.
Proof.
  unfold mapExecute. destruct (argvExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_argv n : forall s bits result,
  drive argvExecute n s bits = Some result ->
  drive mapExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (argvExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_argv_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Definition Tick b a d bits k next rest :=
  choose (mapExecute (State d (site b a))) bits =
    Some (State next (site b k),rest).

Lemma ordinary b a d bits k next rest :
  Step b a d bits k next rest -> Tick b a d bits k next rest.
Proof.
  intro Run. apply lift_argv_step, lift_test_step, lift_loop_step, lift_plt_step,
    lift_caller_step, lift_output_step. exact Run.
Qed.

Lemma chain b a k d bits next rest count final last :
  Tick b a d bits k next rest ->
  drive mapExecute count (State next (site b k)) rest = Some (final,last) ->
  drive mapExecute (Datatypes.S count) (State d (site b a)) bits = Some (final,last).
Proof. unfold Tick. intros One More. cbn [drive]. rewrite One. exact More. Qed.

Definition Fresh p xs :=
  numericDecode p xs = None /\ decodeExtra xs = None /\ decodeCompare xs = None /\
  indirect xs = None /\ decodeDec xs = None /\ decodeTest32 xs = None /\ decodeDec32 xs = None.

Lemma scalar_step b a k d bits xs op n next rest :
  (List.length xs <= 15)%nat -> a+Z.of_nat n = k ->
  (forall tail, Fresh (site b a) (xs ++ tail)) ->
  (forall tail, decodeScalar (xs ++ tail) = Some (op,n)) ->
  choose (runScalar d (site b k) op) bits = Some (State next (site b k),rest) ->
  BytesAt (dmem d) (site b a) xs ->
  Tick b a d bits k next rest.
Proof.
  intros Width Next Miss Decode Run Code.
  destruct (current_prefix 15 _ _ _ Code Width) as [tail Window].
  destruct (Miss tail) as (A & E & C & I & D & T & N).
  assert (Old : argvExecute (State d (site b a)) = Invalid).
  { unfold argvExecute, testExecute, loopExecute, pltExecute, callerExecute, outputExecute.
    cbn [machine pc]. rewrite Window, A, E, C, I, D, T, N. reflexivity. }
  unfold Tick, mapExecute. rewrite Old. cbn [machine pc]. rewrite Window,
    (Decode tail), (advance b a n k Next). exact Run.
Qed.

End X64MainMapDecode.
Print Assumptions X64MainMapDecode.lift_argv X64MainMapDecode.scalar_step.
