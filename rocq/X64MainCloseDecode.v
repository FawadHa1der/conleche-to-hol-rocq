(** Two remaining operand forms on the path to the region allocation:
    C6 /0 with RIP-relative addressing and REX.B + MOV r32,imm32.
    The fallback only runs on Invalid. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64ExecutionBound X64DecodeRM X64OutputExecution X64OutputSteps
  X64CallerExecution X64PLTExecution X64MainAdvance X64MainTest32 X64MainDec32
  X64MainMapDecode.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64ExecutionBound X64DecodeRM X64OutputExecution X64OutputSteps
  X64CallerExecution X64PLTExecution X64MainAdvance X64MainTest32 X64MainDec32
  X64MainMapDecode.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainCloseDecode.

Inductive action :=
| RipByte (delta : Z) (imm : byte)
| UpperImm (r : reg) (x : Z).

Definition decodeClose (xs : list byte) : option (action * nat) :=
  match xs with
  | op :: modrm :: tail =>
    match UB op with
    | 198 =>
      if UB modrm =? 5 then
        match signedLE 4 tail, nth_error tail 4 with
        | Some delta, Some imm => Some (RipByte delta imm,7%nat)
        | _,_ => None
        end
      else None
    | 65 =>
      let code := UB modrm in
      if (184 <=? code) && (code <? 192) then
        match regOf (code-184+8), unsignedLE 4 tail with
        | Some r, Some x => Some (UpperImm r x,6%nat)
        | _,_ => None
        end
      else None
    | _ => None
    end
  | _ => None
  end.

Definition runClose d n op : effect state :=
  match op with
  | RipByte delta imm => writeMem 1 d (add n (W delta)) (W (UB imm))
      (fun out => Done (State out n))
  | UpperImm r x => runExtra d n (Imm32 r x)
  end.

Definition closeExecute s :=
  match mapExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match decodeClose (currentBytes (dmem d) p 15) with
    | Some (op,len) => let n := offset p len in ExecAccess p n (runClose d n op)
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_map_step s bits result :
  choose (mapExecute s) bits = Some result ->
  choose (closeExecute s) bits = Some result.
Proof.
  unfold closeExecute. destruct (mapExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_map n : forall s bits result,
  drive mapExecute n s bits = Some result ->
  drive closeExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (mapExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_map_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Definition Hit b a d bits k next rest :=
  choose (closeExecute (State d (site b a))) bits =
    Some (State next (site b k),rest).

Lemma known b a d bits k next rest :
  Step b a d bits k next rest -> Hit b a d bits k next rest.
Proof. intro Run. apply lift_map_step. exact (ordinary _ _ _ _ _ _ _ Run). Qed.

Lemma follow b a k d bits next rest count final last :
  Hit b a d bits k next rest ->
  drive closeExecute count (State next (site b k)) rest = Some (final,last) ->
  drive closeExecute (Datatypes.S count) (State d (site b a)) bits = Some (final,last).
Proof. unfold Hit. intros One More. cbn [drive]. rewrite One. exact More. Qed.

Lemma close_step b a k d bits xs op n next rest :
  (List.length xs <= 15)%nat -> a + Z.of_nat n = k ->
  (forall tail, Fresh (site b a) (xs ++ tail) /\ decodeScalar (xs ++ tail) = None) ->
  (forall tail, decodeClose (xs ++ tail) = Some (op,n)) ->
  choose (runClose d (site b k) op) bits = Some (State next (site b k),rest) ->
  BytesAt (dmem d) (site b a) xs ->
  Hit b a d bits k next rest.
Proof.
  intros Width Next Miss Decode Run Code.
  destruct (current_prefix 15 _ _ _ Code Width) as [tail Window].
  destruct (Miss tail) as [Old Scalar]. destruct Old as (A & E & C & I & D & T & N).
  assert (Prev : argvExecute (State d (site b a)) = Invalid).
  { unfold argvExecute, testExecute, loopExecute, pltExecute, callerExecute, outputExecute.
    cbn [machine pc]. rewrite Window, A, E, C, I, D, T, N. reflexivity. }
  assert (Base : mapExecute (State d (site b a)) = Invalid).
  { unfold mapExecute. rewrite Prev. cbn [machine pc]. rewrite Window, Scalar. reflexivity. }
  unfold Hit, closeExecute. rewrite Base. cbn [machine pc]. rewrite Window,
    (Decode tail), (advance b a n k Next). exact Run.
Qed.

End X64MainCloseDecode.
Print Assumptions X64MainCloseDecode.lift_map X64MainCloseDecode.close_step.
