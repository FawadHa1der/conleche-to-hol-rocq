(** ca_enter+51 to ca_f_check. The zero-fuel branch reaches the actual
    ca_exhausted label without attempting to push a return address. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64DeclineBytes X64SetupStoreBytes AguaLCompilerFuel.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64DeclineBytes X64SetupStoreBytes AguaLCompilerFuel.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckerCallBytes.

Definition burnPC b := W (b + 1763525).
Definition exhaustedPC b := W (b + 1763538).
Definition checkPC b := W (b + 1844268).
Definition afterCall b := offset (burnPC b) 11.
Definition subBytes := [B 73;B 131;B 238;B 1].
Definition belowBytes := [B 114;B 7].
Definition callBytes := [B 232;B 92;B 59;B 1;B 0].
Definition checkerCallBytes := subBytes ++ belowBytes ++ callBytes.

Definition decodeCall b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 73 :: 131 :: 238 :: imm :: _ =>
      Some (Bin Sub (Reg R14) (Imm (signExtend8 imm)),4%nat)
  | 114 :: disp :: _ =>
      if eqb (W (U p + 2 + signExtend8 disp)) (exhaustedPC b)
      then Some (JumpIf CB "ca_exhausted",2%nat) else None
  | 232 :: a :: c :: d :: e :: _ =>
      if eqb (W (U p + 5 + signExtend32 (littleEndian [a;c;d;e]))) (checkPC b)
      then Some (Call "ca_f_check",5%nat) else None
  | _ => None
  end.
Definition callLabels b name :=
  if String.eqb name "ca_f_check" then checkPC b
  else if String.eqb name "ca_exhausted" then exhaustedPC b else W 0.
Definition callFetch b m p :=
  match decodeCall b p (currentBytes m p 5) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition callExecutable b m := Executable (callLabels b) (callFetch b m).
Fixpoint callRun b (n:nat) (Q:state -> Prop) (s:state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (callRun b k Q)
      (execute (callExecutable b (dmem (machine s))) s)
  end.

Lemma call_step b n Q d p xs op :
  BytesAt (dmem d) p xs -> (List.length xs <= 5)%nat ->
  (forall rest, decodeCall b p (xs ++ rest) = Some (op,List.length xs)) ->
  All (callRun b n Q) (interp (callLabels b) (offset p (List.length xs)) op d
    (fun t => Done (State t (offset p (List.length xs)))) (fun a t => Done (State t a))) ->
  callRun b (Datatypes.S n) Q (State d p).
Proof.
  intros Loaded Width Decode Next.
  destruct (current_prefix 5 _ _ _ Loaded Width) as [rest Window].
  cbn [callRun]. unfold execute,callExecutable. cbn [fetch machine pc].
  unfold callFetch. rewrite Window,Decode. exact Next.
Qed.

Lemma rel_target b i n delta :
  W (U (offset (burnPC b) i) + n + delta) =
    W (b + (1763525 + Z.of_nat i + n + delta)).
Proof.
  assert (At : offset (burnPC b) i = W (b + 1763525 + Z.of_nat i)).
  { unfold offset,burnPC. now rewrite U_W,W_add_mod. }
  rewrite At,U_W.
  rewrite <- (Z.add_assoc ((b + 1763525 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.

Lemma below_decoded b rest :
  decodeCall b (offset (burnPC b) 4) (belowBytes ++ rest) =
    Some (JumpIf CB "ca_exhausted",2%nat).
Proof.
  change ((if eqb (W (U (offset (burnPC b) 4) + 2 + 7)) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",2%nat) else None) = Some (JumpIf CB "ca_exhausted",2%nat)).
  rewrite rel_target. change ((if eqb (exhaustedPC b) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",2%nat) else None) = Some (JumpIf CB "ca_exhausted",2%nat)).
  now rewrite eqb_refl.
Qed.
Lemma call_decoded b rest :
  decodeCall b (offset (burnPC b) 6) (callBytes ++ rest) =
    Some (Call "ca_f_check",5%nat).
Proof.
  change ((if eqb (W (U (offset (burnPC b) 6) + 5 + 80732)) (checkPC b)
    then Some (Call "ca_f_check",5%nat) else None) = Some (Call "ca_f_check",5%nat)).
  rewrite rel_target. change ((if eqb (checkPC b) (checkPC b)
    then Some (Call "ca_f_check",5%nat) else None) = Some (Call "ca_f_check",5%nat)).
  now rewrite eqb_refl.
Qed.

Theorem actual_burn b d n Q :
  BytesAt (dmem d) (burnPC b) (subBytes ++ belowBytes) ->
  callRun b n Q (State (burned d) (if U (regs d R14) =? 0
    then exhaustedPC b else offset (burnPC b) 6)) ->
  callRun b (2+n) Q (State d (burnPC b)).
Proof.
  intros Loaded Next. destruct (bytes_split _ _ _ _ Loaded) as [SubCode Below].
  eapply call_step with (xs:=subBytes) (op:=Bin Sub (Reg R14) (Imm 1));
    [exact SubCode|cbn [subBytes List.length]; lia|intros; reflexivity|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  change (callRun b (Datatypes.S n) Q (State (burned d) (offset (burnPC b) 4))).
  eapply call_step with (xs:=belowBytes) (op:=JumpIf CB "ca_exhausted");
    [exact Below|cbn [belowBytes List.length]; lia|apply below_decoded|].
  cbn [interp]. rewrite empty_carry,offset_add.
  destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma call_write (Q:state -> Prop) d ret target :
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState d ret) target) ->
  All Q (writeMem 8 (setReg d RSP (callSP d)) (callSP d) ret
    (fun t => Done (State t target))).
Proof.
  intros Owned Next. apply writeMem_wp. split; [exact Owned|exact Next].
Qed.

Lemma call_return_pc b :
  offset (offset (burnPC b) 6) (List.length callBytes) = afterCall b.
Proof. rewrite offset_add. reflexivity. Qed.

Lemma call_execute b d (Q:state -> Prop) :
  BytesAt (dmem d) (offset (burnPC b) 6) callBytes ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState d (afterCall b)) (checkPC b)) ->
  callRun b 1 Q (State d (offset (burnPC b) 6)).
Proof.
  intros Code Owned Next.
  eapply call_step with (xs:=callBytes) (op:=Call "ca_f_check");
    [exact Code|cbn [callBytes List.length]; lia|apply call_decoded|].
  rewrite call_return_pc. cbn [interp].
  exact (call_write Q d (afterCall b) (checkPC b) Owned Next).
Qed.

Theorem actual_checker_call b d (Q:state -> Prop) :
  BytesAt (dmem d) (burnPC b) checkerCallBytes ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterCall b)) (checkPC b)) ->
  callRun b 3 Q (State d (burnPC b)).
Proof.
  intros Loaded Fuel Owned Next. unfold checkerCallBytes in Loaded.
  rewrite app_assoc in Loaded.
  destruct (bytes_split _ _ _ _ Loaded) as [Burn CallCode].
  eapply actual_burn with (n:=1%nat); [exact Burn|].
  assert (Nonzero : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite Nonzero.
  apply call_execute.
  - rewrite burned_memory. exact CallCode.
  - rewrite burned_memory. unfold callSP. rewrite burned_frame by discriminate. exact Owned.
  - exact Next.
Qed.
End X64CheckerCallBytes.
Print Assumptions X64CheckerCallBytes.actual_checker_call.
