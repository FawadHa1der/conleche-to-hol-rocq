(** The eighteen bytes at ELF virtual 0x1ae871 (file 0x1ad871), SHA256
    1f09cb4e54ab4926648f4f51db389392ab24031618d01c9fe395ab0a590fb934.
    MOV RDI,R8; MOV RSI,abiFuelM; JMP ca_enter skips the fifteen-byte
    ca_abi_decline block. All fetches use current memory. Execution ends
    at 0x1ae892 before fetching ca_enter. Addresses use the existing
    modulo-64-bit scalar semantics; loading and hardware remain external. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64DeclineBytes
  X64SetupStoreBytes X64SetupStoreSequence AguaLAbiLayout AguaLAbiBinaryCode
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiHead AguaLAbiHeadOwned
  AguaLAbiTail AguaLAbiExecute.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64DeclineBytes
  X64SetupStoreBytes X64SetupStoreSequence AguaLAbiLayout AguaLAbiBinaryCode
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiHead AguaLAbiHeadOwned
  AguaLAbiTail AguaLAbiExecute.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SetupTailBytes.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM.

Definition tailPC b := W (b + 1763441).
Definition enterPC b := W (b + 1763474).
Definition moveBytes := [B 76; B 137; B 199].
Definition fuelBytes :=
  [B 72; B 190; B 254; B 255; B 255; B 255; B 255; B 255; B 255; B 63].
Definition jumpBytes := [B 233; B 15; B 0; B 0; B 0].
Definition tailBytes := moveBytes ++ fuelBytes ++ jumpBytes.

Definition decodeTail b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 76 :: 137 :: 199 :: _ => Some (Mov64 (Reg RDI) (RM (Reg R8)), 3%nat)
  | 72 :: 190 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Mov64 (Reg RSI) (Imm (X64DeclineBytes.littleEndian [a;c;d;e;f;g;h;i])), 10%nat)
  | 233 :: a :: c :: d :: e :: _ =>
      let target := W (U p + 5 + signExtend32 (X64DeclineBytes.littleEndian [a;c;d;e])) in
      if eqb target (enterPC b) then Some (Jump "ca_enter", 5%nat) else None
  | _ => None
  end.
Definition tailLabels b name :=
  if String.eqb name "ca_enter" then enterPC b else W 0.
Definition tailFetch b m p :=
  match decodeTail b p (currentBytes m p 10) with
  | Some (op, width) => Some (op, offset p width)
  | None => None
  end.
Definition tailExecutable b m := Executable (tailLabels b) (tailFetch b m).

(** Keep every successful store fetch unchanged. Only otherwise try the
    tail decoder, which checks the concrete relative jump destination. *)
Definition tailExecute b s :=
  let m := dmem (machine s) in
  match storeFetch m (pc s) with
  | Some _ => execute (storeExecutable m) s
  | None => execute (tailExecutable b m) s
  end.
Fixpoint tailRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (tailRun b k Q) (tailExecute b s)
  end.

Lemma continue_stores b n k (P Q : state -> Prop) s :
  storeRun n P s -> (forall t, P t -> tailRun b k Q t) -> tailRun b (n + k) Q s.
Proof.
  revert s. induction n as [|n IH]; intros s First Next.
  - apply Next. exact First.
  - change (All (storeRun n P) (execute (storeExecutable (dmem (machine s))) s)) in First.
    change (All (tailRun b (n + k) Q) (tailExecute b s)).
    unfold tailExecute. cbn zeta.
    destruct (storeFetch (dmem (machine s)) (pc s)) eqn:Fetch.
    + eapply All_mono; [|exact First]. intros t Prefix. apply IH; assumption.
    + unfold execute, storeExecutable in First. cbn [fetch] in First.
      rewrite Fetch in First. exact (False_rect _ First).
Qed.

Lemma tail_step b n Q d p xs op :
  BytesAt (dmem d) p xs -> (List.length xs <= 10)%nat ->
  (forall rest, decodeStore (xs ++ rest) = None) ->
  (forall rest, decodeTail b p (xs ++ rest) = Some (op, List.length xs)) ->
  All (tailRun b n Q) (interp (tailLabels b) (offset p (List.length xs)) op d
    (fun t => Done (State t (offset p (List.length xs)))) (fun a t => Done (State t a))) ->
  tailRun b (Datatypes.S n) Q (State d p).
Proof.
  intros Loaded Width Miss Decode Next.
  destruct (current_prefix 10 _ _ _ Loaded Width) as [rest Window].
  cbn [tailRun]. unfold tailExecute. cbn [machine pc].
  unfold storeFetch. rewrite Window, Miss.
  unfold execute, tailExecutable. cbn [fetch machine pc].
  unfold tailFetch. rewrite Window, Decode. exact Next.
Qed.

Lemma tail_offset b i : offset (tailPC b) i = W (b + 1763441 + Z.of_nat i).
Proof. unfold offset, tailPC. now rewrite U_W, W_add_mod. Qed.
Lemma decode_jump b rest :
  decodeTail b (offset (tailPC b) 13) (jumpBytes ++ rest) =
    Some (Jump "ca_enter", List.length jumpBytes).
Proof.
  change ((if eqb (W (U (offset (tailPC b) 13) + 5 + 15)) (enterPC b)
    then Some (Jump "ca_enter", 5%nat) else None) = Some (Jump "ca_enter", 5%nat)).
  rewrite tail_offset, U_W.
  replace ((b + 1763441 + Z.of_nat 13) mod wordModulus + 5 + 15)
    with ((b + 1763441 + Z.of_nat 13) mod wordModulus + 20) by ring.
  rewrite W_add_mod.
  replace (b + 1763441 + Z.of_nat 13 + 20) with (b + 1763474) by lia.
  unfold enterPC. now rewrite eqb_refl.
Qed.
Lemma fuel_value : W 4611686018427387902 = W (Z.of_nat abiFuelM).
Proof. rewrite abi_fuel_binary. reflexivity. Qed.

Theorem actual_tail b d (Q : state -> Prop) :
  BytesAt (dmem d) (tailPC b) tailBytes ->
  Q (State (setupEnterState d) (enterPC b)) ->
  tailRun b 3 Q (State d (tailPC b)).
Proof.
  intros Loaded Next. unfold tailBytes in Loaded.
  destruct (bytes_split _ _ _ _ Loaded) as [Move Rest].
  destruct (bytes_split _ _ _ _ Rest) as [Fuel JumpBytes].
  cbn [moveBytes fuelBytes List.length] in Fuel, JumpBytes.
  rewrite offset_add in JumpBytes.
  eapply tail_step with (xs := moveBytes) (op := Mov64 (Reg RDI) (RM (Reg R8)));
    [exact Move|cbn [moveBytes List.length]; lia|intros; reflexivity|intros; reflexivity|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply tail_step with (xs := fuelBytes) (op := Mov64 (Reg RSI) (Imm 4611686018427387902));
    [exact Fuel|cbn [fuelBytes List.length]; lia|intros; reflexivity|intros; reflexivity|].
  cbn [interp readOp]. rewrite writeReg64, fuel_value. cbn [All].
  rewrite offset_add.
  change (tailRun b 1 Q (State (setupEnterState d) (offset (tailPC b) 13))).
  eapply tail_step with (xs := jumpBytes) (op := Jump "ca_enter");
    [exact JumpBytes|cbn [jumpBytes List.length]; lia|intros; reflexivity|exact (decode_jump b)|].
  cbn [interp]. exact Next.
Qed.

(** Reuse the established stores and head contracts. The execution theorem
    below derives this store result from the loaded instruction bytes. *)
Lemma stores_tail_fields t d stored :
  SetupStoresResult 0 (abiVals t) (headState t d) stored ->
  SetupExecuted t d (setupEnterState stored).
Proof.
  intro Stores.
  destruct (setup_enter_fields stored) as [Table [Fuel [Memory [Vectors Registers]]]].
  destruct (abi_head_fields t d) as [HeadMemory [HeadVectors [_ HeadRegisters]]].
  constructor.
  - rewrite Table, (setup_stores_regs Stores) by discriminate. apply HeadRegisters; discriminate.
  - exact Fuel.
  - intros r A D I. rewrite Registers by assumption.
    rewrite (setup_stores_regs Stores) by assumption. apply HeadRegisters, A.
  - rewrite Vectors, (setup_stores_zmms Stores). exact HeadVectors.
  - rewrite Memory, (setup_stores_memory Stores). apply initialized_head_same.
Qed.

Theorem actual_abi_stores_tail b t gs d p :
  SequenceMatches 0 gs (abiVals t) ->
  BytesAt (dmem (headState t d)) p (sequenceBytes gs ++ tailBytes) ->
  StoresApart (headState t d) p 0 gs tailBytes ->
  SetupOwned 0 (abiVals t) (headState t d) ->
  offset p (List.length (sequenceBytes gs)) = tailPC b ->
  tailRun b (sequenceSteps gs + 3)
    (fun s => pc s = enterPC b /\ SetupExecuted t d (machine s))
    (State (headState t d) p).
Proof.
  intros Match Loaded Apart Owned Link.
  pose proof (actual_abi_store_sequence t gs (headState t d) p tailBytes
    Match Loaded Apart Owned) as Stores.
  eapply continue_stores; [exact Stores|].
  intros [ready here] [At [Result Code]]. cbn [pc machine] in At, Result, Code.
  subst here. rewrite Link in Code |- *.
  apply actual_tail; [exact Code|]. split; [reflexivity|].
  apply stores_tail_fields. exact Result.
Qed.
Print Assumptions actual_tail.
Print Assumptions actual_abi_stores_tail.
End X64SetupTailBytes.
