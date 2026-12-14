(** Descriptor writes in ca_setup. Each group loads an optional immediate,
    optionally adds R8, then writes one register to [R8 + displacement].
    The encoding is a list of actual bytes, including the ModR/M octet.
    Execution uses a separate decoder on current memory at every step.
    No fetch equation, Host, or data outcome is a group premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64RegFrame
  X64FullFrame X64DeclineBytes X64SetupGuardBytes AguaLAbiLayout AguaLAbiStores
  AguaLAbiStoreStep.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64RegFrame
  X64FullFrame X64DeclineBytes X64SetupGuardBytes AguaLAbiLayout AguaLAbiStores
  AguaLAbiStoreStep.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SetupStoreBytes.
Local Opaque Nat.pow abiSlot abiStack.

(** A truncated window still decodes if the complete instruction is present.
    This matters for the final instruction of a bounded slice. *)
Fixpoint currentBytes (m : memory) (p : word) (n : nat) : list byte :=
  match n with
  | O => []
  | Datatypes.S k =>
    match m p with
    | None => []
    | Some x => x :: currentBytes m (add p (W 1)) k
    end
  end.
Definition BytesAt (m : memory) p (xs : list byte) :=
  forall i x, nth_error xs i = Some x -> m (offset p i) = Some x.

Lemma bytes_split m p xs ys : BytesAt m p (xs ++ ys) ->
  BytesAt m p xs /\ BytesAt m (offset p (List.length xs)) ys.
Proof.
  intro Loaded. split; intros i x Cell.
  - apply Loaded. rewrite nth_error_app1; [exact Cell|].
    apply nth_error_Some. rewrite Cell. discriminate.
  - rewrite offset_add. apply Loaded. rewrite nth_error_app2 by lia.
    replace (List.length xs + i - List.length xs)%nat with i by lia. exact Cell.
Qed.
Lemma current_prefix n m p xs : BytesAt m p xs -> (List.length xs <= n)%nat ->
  exists rest, currentBytes m p n = xs ++ rest.
Proof.
  revert p xs. induction n as [|n IH]; intros p xs Loaded Bound.
  - destruct xs; [exists []; reflexivity|inversion Bound].
  - destruct xs as [|x xs].
    + exists (currentBytes m p (Datatypes.S n)). reflexivity.
    + pose proof (Loaded 0%nat x eq_refl) as Head. rewrite offset_zero in Head.
      assert (Tail : BytesAt m (add p (W 1)) xs).
      { intros i y Cell. rewrite offset_next. apply Loaded. exact Cell. }
      destruct (IH _ _ Tail ltac:(cbn [List.length] in Bound; lia)) as [rest Read].
      exists rest. cbn [currentBytes]. now rewrite Head, Read.
Qed.

(** This is the complete set of register sources used by the pinned
    descriptor stores. REX.W+B selects qword operands and base R8.
    The ModR/M modes 00, 01, 10 use no displacement, disp8 and disp32. *)
Definition decodeSource (bits : Z) :=
  match bits with
  | 0 => Some RAX | 8 => Some RCX | 16 => Some RDX
  | 48 => Some RSI | 56 => Some RDI | _ => None
  end.
Definition writeOp r disp := Mov64 (Mem (Addr R8 None disp)) (RM (Reg r)).
Definition addBaseOp := Bin Add (Reg RAX) (RM (Reg R8)).
Definition loadOp z := Mov64 (Reg RAX) (Imm z).
Definition decodeStore (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 184 :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
      Some (loadOp (X64DeclineBytes.littleEndian [a;b;c;d;e;f;g;h]), 10%nat)
  | 72 :: 199 :: 192 :: a :: b :: c :: d :: _ =>
      Some (loadOp (signExtend32 (X64DeclineBytes.littleEndian [a;b;c;d])), 7%nat)
  | 76 :: 1 :: 192 :: _ => Some (addBaseOp, 3%nat)
  | 73 :: 137 :: modrm :: tail =>
    match decodeSource (modrm mod 64) with
    | None => None
    | Some r =>
      if modrm <? 64 then Some (writeOp r 0, 3%nat)
      else if modrm <? 128 then
        match tail with
        | a :: _ => Some (writeOp r (signExtend8 a), 4%nat)
        | _ => None
        end
      else if modrm <? 192 then
        match tail with
        | a :: b :: c :: d :: _ =>
            Some (writeOp r (signExtend32 (X64DeclineBytes.littleEndian [a;b;c;d])), 7%nat)
        | _ => None
        end
      else None
    end
  | _ => None
  end.
Definition storeFetch m p :=
  match decodeStore (currentBytes m p 10) with
  | Some (op, width) => Some (op, offset p width)
  | None => None
  end.
Definition storeExecutable m := Executable (fun _ => W 0) (storeFetch m).
Fixpoint storeRun (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
      All (storeRun k Q) (execute (storeExecutable (dmem (machine s))) s)
  end.

Lemma store_step n Q d p xs op :
  BytesAt (dmem d) p xs -> (List.length xs <= 10)%nat ->
  (forall rest, decodeStore (xs ++ rest) = Some (op, List.length xs)) ->
  All (storeRun n Q) (interp (fun _ => W 0) (offset p (List.length xs)) op d
    (fun t => Done (State t (offset p (List.length xs)))) (fun a t => Done (State t a))) ->
  storeRun (Datatypes.S n) Q (State d p).
Proof.
  intros Loaded Width Decode Next.
  destruct (current_prefix 10 _ _ _ Loaded Width) as [rest Window].
  cbn [storeRun]. unfold execute, storeExecutable. cbn [fetch machine pc].
  unfold storeFetch. rewrite Window, Decode. exact Next.
Qed.

(** Payloads consist of bytes in file order. These constructors distinguish
    the two MOV encodings even when their values happen to agree. *)
Inductive StoreLiteral :=
| Lit64 : byte -> byte -> byte -> byte -> byte -> byte -> byte -> byte -> StoreLiteral
| Lit32 : byte -> byte -> byte -> byte -> StoreLiteral.
Inductive StoreSource := SrcAX | SrcCX | SrcDX | SrcSI | SrcDI.
Inductive StoreDisp :=
| Disp0
| Disp8 : byte -> StoreDisp
| Disp32 : byte -> byte -> byte -> byte -> StoreDisp.
Inductive StorePrefix :=
| Direct : StoreSource -> StorePrefix
| Literal : StoreLiteral -> StorePrefix
| Relative : StoreLiteral -> StorePrefix.
Record StoreGroup := Group { prefix : StorePrefix; disp : StoreDisp }.

Definition literalBytes lit :=
  match lit with
  | Lit64 a b c d e f g h => [B 72; B 184; a;b;c;d;e;f;g;h]
  | Lit32 a b c d => [B 72; B 199; B 192; a;b;c;d]
  end.
Definition literalZ lit :=
  match lit with
  | Lit64 a b c d e f g h => X64DeclineBytes.littleEndian (map UB [a;b;c;d;e;f;g;h])
  | Lit32 a b c d => signExtend32 (X64DeclineBytes.littleEndian (map UB [a;b;c;d]))
  end.
Definition sourceReg src :=
  match src with
  | SrcAX => RAX | SrcCX => RCX | SrcDX => RDX | SrcSI => RSI | SrcDI => RDI
  end.
Definition sourceBits src : Z :=
  match src with
  | SrcAX => 0 | SrcCX => 8 | SrcDX => 16 | SrcSI => 48 | SrcDI => 56
  end.
Definition dispZ dx :=
  match dx with
  | Disp0 => 0
  | Disp8 a => signExtend8 (UB a)
  | Disp32 a b c d => signExtend32 (X64DeclineBytes.littleEndian (map UB [a;b;c;d]))
  end.
Definition writeBytes src dx :=
  let bits := sourceBits src in
  B 73 :: B 137 ::
  match dx with
  | Disp0 => [B bits]
  | Disp8 a => [B (64 + bits); a]
  | Disp32 a b c d => [B (128 + bits); a;b;c;d]
  end.
Definition addBaseBytes := [B 76; B 1; B 192].
Definition prefixBytes pre :=
  match pre with
  | Direct _ => []
  | Literal lit => literalBytes lit
  | Relative lit => literalBytes lit ++ addBaseBytes
  end.
Definition prefixSource pre := match pre with Direct src => src | _ => SrcAX end.
Definition prefixSteps pre : nat :=
  match pre with Direct _ => 0 | Literal _ => 1 | Relative _ => 2 end.
Definition groupBytes g :=
  prefixBytes (prefix g) ++ writeBytes (prefixSource (prefix g)) (disp g).
Definition groupSteps g := (prefixSteps (prefix g) + 1)%nat.
Definition PrefixMatches pre v : Prop :=
  match pre, v with
  | Direct src, SetupReg r => sourceReg src = r
  | Literal lit, SetupImm w => W (literalZ lit) = w
  | Relative lit, SetupAddr a => W (literalZ lit) = W (Z.of_nat a)
  | _, _ => False
  end.
Definition GroupMatches off g v :=
  dispZ (disp g) = Z.of_nat off /\ PrefixMatches (prefix g) v.

Lemma decode_load lit rest : decodeStore (literalBytes lit ++ rest) =
  Some (loadOp (literalZ lit), List.length (literalBytes lit)).
Proof. destruct lit; reflexivity. Qed.
Lemma decode_add_base rest : decodeStore (addBaseBytes ++ rest) =
  Some (addBaseOp, List.length addBaseBytes).
Proof. reflexivity. Qed.
Lemma decode_write src dx rest : decodeStore (writeBytes src dx ++ rest) =
  Some (writeOp (sourceReg src) (dispZ dx), List.length (writeBytes src dx)).
Proof. destruct src, dx; reflexivity. Qed.

Lemma run_load n Q d p lit : BytesAt (dmem d) p (literalBytes lit) ->
  storeRun n Q (State (setReg d RAX (W (literalZ lit))) (offset p (List.length (literalBytes lit)))) ->
  storeRun (Datatypes.S n) Q (State d p).
Proof.
  intros Loaded Next. eapply store_step; [exact Loaded| |exact (decode_load lit)|].
  - destruct lit; cbn [literalBytes List.length]; lia.
  - cbn [loadOp interp readOp]. rewrite writeReg64. exact Next.
Qed.

Definition addedBase d :=
  let a := regs d R8 in
  let b := regs d RAX in
  setReg (setFlags d (addFlags a b (add a b))) RAX (add a b).
Lemma run_add_base n Q d p : BytesAt (dmem d) p addBaseBytes ->
  storeRun n Q (State (addedBase d) (offset p (List.length addBaseBytes))) ->
  storeRun (Datatypes.S n) Q (State d p).
Proof.
  intros Loaded Next. eapply store_step; [exact Loaded| |exact decode_add_base|].
  - cbn [addBaseBytes List.length]. lia.
  - cbn [addBaseOp interp readOp]. rewrite readReg64, readReg64, writeReg64. exact Next.
Qed.
Lemma added_value d w a : w = W (Z.of_nat a) ->
  RegValue (oneReg RAX) d (addedBase (setReg d RAX w)) RAX
    (W (U (regs d R8) + Z.of_nat a)).
Proof.
  intro Value. constructor.
  - constructor; try reflexivity. intros r Away.
    cbn [addedBase regs setReg setFlags]. now rewrite !putReg_other by exact Away.
  - change (add (regs d R8) w = W (U (regs d R8) + Z.of_nat a)).
    rewrite Value. unfold add. now rewrite U_W, Z.add_comm, W_add_mod, Z.add_comm.
Qed.

Lemma run_prefix n Q d p pre v :
  BytesAt (dmem d) p (prefixBytes pre) -> PrefixMatches pre v ->
  (forall t, RegValue (oneReg RAX) d t (sourceReg (prefixSource pre))
    (setupValueOf (regs d) v) ->
    storeRun n Q (State t (offset p (List.length (prefixBytes pre))))) ->
  storeRun (prefixSteps pre + n) Q (State d p).
Proof.
  intros Loaded Match Next. destruct pre as [src|lit|lit]; destruct v as [r|w|a];
    cbn [PrefixMatches] in Match; try contradiction.
  - subst r. cbn [prefixBytes List.length] in Next. rewrite offset_zero in Next.
    apply Next. constructor; [apply rf_refl|reflexivity].
  - eapply run_load; [exact Loaded|]. apply Next. subst w. apply rv_reg.
  - cbn [prefixBytes] in Loaded, Next.
    destruct (bytes_split _ _ _ _ Loaded) as [Load AddBytes].
    eapply run_load; [exact Load|]. apply run_add_base; [exact AddBytes|].
    rewrite offset_add, <- List.length_app. apply Next. apply added_value. exact Match.
Qed.

Lemma run_write n Q d t p src dx off v :
  BytesAt (dmem d) p (writeBytes src dx) -> dispZ dx = Z.of_nat off ->
  RegValue (oneReg RAX) d t (sourceReg src) (setupValueOf (regs d) v) ->
  (exists old, load 8 (dmem d) (setupAddress d off) = Some old) ->
  (forall ready, SetupStored off v d ready ->
    storeRun n Q (State ready (offset p (List.length (writeBytes src dx))))) ->
  storeRun (Datatypes.S n) Q (State t p).
Proof.
  intros Loaded Displacement Value Owned Next. pose proof (rv_frame Value) as Frame.
  assert (Here : BytesAt (dmem t) p (writeBytes src dx)).
  { rewrite (rf_memory Frame). exact Loaded. }
  eapply store_step; [exact Here| |exact (decode_write src dx)|].
  - destruct dx; cbn [writeBytes List.length]; lia.
  - cbn [writeOp interp readOp]. rewrite readReg64. cbn [writeRM].
    pose proof (@setup_address_frame d t off Frame) as Address.
    change (addr t (Addr R8 None (Z.of_nat off)) = setupAddress d off) in Address.
    rewrite Displacement, Address, (rv_value Value).
    apply writeMem_wp. rewrite (rf_memory Frame). split; [exact Owned|].
    cbn [All]. apply Next. constructor.
    + constructor.
      * exact (rf_regs Frame).
      * intros q Outside. cbn [dmem setMem]. apply store_word_frame.
        intros j J Equal. apply Outside. exists j. split; assumption.
      * exact (rf_zmms Frame).
    + reflexivity.
Qed.

Theorem actual_store_group n Q d p off g v :
  GroupMatches off g v -> BytesAt (dmem d) p (groupBytes g) ->
  (exists old, load 8 (dmem d) (setupAddress d off) = Some old) ->
  (forall t, SetupStored off v d t ->
    storeRun n Q (State t (offset p (List.length (groupBytes g))))) ->
  storeRun (groupSteps g + n) Q (State d p).
Proof.
  intros [Disp Match] Loaded Owned Next. unfold groupBytes in Loaded, Next.
  destruct (bytes_split _ _ _ _ Loaded) as [Start Write].
  unfold groupSteps. rewrite <- Nat.add_assoc.
  eapply run_prefix; [exact Start|exact Match|]. intros t Value.
  eapply run_write; [exact Write|exact Disp|exact Value|exact Owned|].
  intros ready Stored. rewrite offset_add, <- List.length_app. apply Next. exact Stored.
Qed.

(** checker.s lines 21900-21902, file 0x198111, PIE virtual 0x199111.
    SHA256 c32fd177badc26b9910847560a7db513f1009702a9f76135fb44e8456b3e4380.
    The address is the first value in abiVals for every table. *)
Definition firstGroup :=
  Group (Relative (Lit64 (B 0) (B 0) (B 0) (B 64) (B 8) (B 0) (B 0) (B 0))) Disp0.
Definition firstBytes : list Z := [72;184;0;0;0;64;8;0;0;0;76;1;192;73;137;0].
Lemma first_encoding : groupBytes firstGroup = map B firstBytes.
Proof. reflexivity. Qed.
Lemma first_matches : GroupMatches 0 firstGroup (SetupAddr (abiSlot + abiStack)).
Proof.
  split; [reflexivity|].
  cbn [firstGroup prefix PrefixMatches].
  rewrite Nat2Z.inj_add, abi_slot_value, abi_stack_value. reflexivity.
Qed.
Theorem actual_first_store b d :
  BytesAt (dmem d) (guardPC b 39) (map B firstBytes) ->
  (exists old, load 8 (dmem d) (setupAddress d 0) = Some old) ->
  storeRun 3
    (fun s => pc s = W (b + 1675553) /\
      SetupStored 0 (SetupAddr (abiSlot + abiStack)) d (machine s))
    (State d (guardPC b 39)).
Proof.
  intros Loaded Owned.
  eapply actual_store_group with (n := O) (g := firstGroup)
    (v := SetupAddr (abiSlot + abiStack)%nat) (off := O).
  - exact first_matches.
  - now rewrite first_encoding.
  - exact Owned.
  - intros ready Stored. split; [|exact Stored].
    change (offset (guardPC b 39) 16 = W (b + 1675553)).
    rewrite guard_address. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Print Assumptions actual_store_group.
Print Assumptions actual_first_store.
End X64SetupStoreBytes.
