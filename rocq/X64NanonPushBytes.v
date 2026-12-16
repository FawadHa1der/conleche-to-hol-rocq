(** Reached ranges of ca_f_nanon_push in checker.s, lines 139739–139808
    and 140344–140350. The PIE entry is VA 0x225468. The first 363
    bytes and final 22 bytes are sufficient on the non-growing path.
    The 2,508-byte growth branch is skipped by a checked rel32 JAE.
    SHA256 of the two ranges in the X64DeclineBytes image:
    ff85e9ca75aebb4171b0a5cd2855e597cd12bbad2a410fc5eb79d16bb14c3478
    6d577ce03d17315e387ebe274990f01de860f4bc1377913f9e38257f38e309ae *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64NanonPushBytes.

Definition front : list Z := [
  72;129;236;216;0;0;0;
  72;137;254;
  72;131;230;1;
  72;137;60;36;
  76;137;68;36;8;
  72;199;192;34;0;0;0;
  72;3;4;36;
  73;59;135;120;11;0;0;
  15;131;68;148;248;255;
  73;139;132;199;64;168;0;0;
  72;137;68;36;16;
  72;129;124;36;16;0;0;0;4;
  15;131;40;148;248;255;
  73;139;132;247;208;7;0;0;
  72;59;68;36;16;
  119;17;
  72;199;192;48;2;0;0;
  72;137;195;
  233;17;148;248;255;
  235;0;
  72;139;68;36;16;
  72;137;68;36;24;
  73;139;132;247;40;2;0;0;
  72;139;0;
  72;137;68;36;40;
  72;139;68;36;24;
  73;59;132;247;208;7;0;0;
  15;131;219;147;248;255;
  73;139;140;247;24;2;0;0;
  72;199;4;193;0;0;0;0;
  73;199;194;0;0;0;0;
  73;139;132;247;40;2;0;0;
  72;139;64;8;
  72;131;192;2;
  72;137;68;36;56;
  73;139;135;48;170;0;0;
  72;15;175;4;36;
  72;3;68;36;16;
  72;131;192;1;
  72;139;76;36;8;
  72;209;225;
  72;3;76;36;56;
  73;59;140;247;224;7;0;0;
  15;131;127;147;248;255;
  73;139;148;247;40;2;0;0;
  72;137;4;202;
  72;139;68;36;8;
  72;209;224;
  72;3;68;36;56;
  72;131;192;1;
  73;59;132;247;224;7;0;0;
  15;131;84;147;248;255;
  73;139;140;247;40;2;0;0;
  76;137;20;193;
  72;139;68;36;16;
  72;131;192;1;
  72;139;12;36;
  72;131;225;1;
  72;131;193;34;
  73;137;132;207;64;168;0;0;
  72;139;68;36;40;
  72;131;192;8;
  72;107;192;3;
  72;139;76;36;16;
  72;131;193;1;
  72;193;225;2;
  72;57;200;
  15;131;204;9;0;0].
Definition tail : list Z := [
  72;139;68;36;16;
  235;7;
  72;199;192;0;0;0;0;
  72;129;196;216;0;0;0;
  195].

Definition pushPC b i := offset (nanonPushPC b) i.
Definition PushImage b m :=
  BytesAt m (nanonPushPC b) (map B front) /\
  BytesAt m (pushPC b 2871) (map B tail).
Definition PushRange i := (i < 363 \/ 2871 <= i < 2893)%nat.

Lemma start_pc b : pushPC b 0 = nanonPushPC b.
Proof. apply offset_zero. Qed.

Lemma image_frame b m m' :
  PushImage b m -> (forall i, PushRange i -> m' (pushPC b i) = m (pushPC b i)) ->
  PushImage b m'.
Proof.
  intros [Front Tail] Keep. split; intros i x Cell.
  - assert (I : (i < 363)%nat).
    { change (i < List.length (map B front))%nat.
      apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Keep i (or_introl I)) (Front i x Cell)).
  - assert (I : (i < 22)%nat).
    { change (i < List.length (map B tail))%nat.
      apply nth_error_Some. rewrite Cell. discriminate. }
    unfold pushPC. rewrite offset_add.
    specialize (Tail i x Cell). unfold pushPC in Tail. rewrite offset_add in Tail.
    exact (eq_trans (Keep (2871+i)%nat ltac:(unfold PushRange; lia)) Tail).
Qed.

Definition piece i width :=
  firstn width (if Nat.ltb i 363 then skipn i (map B front)
                else skipn (i-2871) (map B tail)).
Definition Row b i width target op :=
  PushRange i /\ List.length (piece i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (pushPC b i) (piece i width) = Some (op,width).

Lemma piece_loaded b m i width : PushRange i -> PushImage b m ->
  BytesAt m (pushPC b i) (piece i width).
Proof.
  intros Range [Front Tail]. unfold piece. destruct (Nat.ltb i 363) eqn:LT.
  - exact (subpiece_loaded _ _ _ i width Front).
  - apply Nat.ltb_ge in LT. unfold PushRange in Range.
    pose proof (subpiece_loaded _ _ _ (i-2871) width Tail) as Read.
    unfold pushPC in Read. rewrite offset_add in Read.
    replace (2871+(i-2871))%nat with i in Read by lia. exact Read.
Qed.

Lemma push_step b n Q d i width target op :
  Row b i width target op -> PushImage b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (pushPC b (i+width)) op d
      (fun t => Done (State t (pushPC b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (pushPC b i)).
Proof.
  intros [Range [Size [Width Dec]]] Image Next.
  pose proof (piece_loaded b (dmem d) i width Range Image) as Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (pushPC b i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  assert (Addr : offset (pushPC b i) width = pushPC b (i+width)).
  { unfold pushPC. apply offset_add. }
  rewrite Addr. exact Next.
Qed.

Lemma pc_address b i : pushPC b i = W (b + 2249832 + Z.of_nat i).
Proof. unfold pushPC, nanonPushPC, offset. now rewrite U_W, W_add_mod. Qed.

Lemma displacement b i width z :
  add (offset (pushPC b i) width) (W z) =
    W (b + 2249832 + Z.of_nat (i+width) + z).
Proof.
  assert (Step : offset (pushPC b i) width = pushPC b (i+width)).
  { unfold pushPC. apply offset_add. }
  rewrite Step, pc_address. unfold add.
  rewrite !U_W, W_add_mod.
  rewrite (Z.add_comm _ (z mod wordModulus)), W_add_mod, (Z.add_comm z). reflexivity.
Qed.

Local Ltac literal :=
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|reflexivity].

Lemma op_0 b : Row b 0 7 (W 0) (Bin Sub (Reg RSP) (Imm 216)).
Proof. literal. Qed.
Lemma op_7 b : Row b 7 3 (W 0) (Mov64 (Reg RSI) (RM (Reg RDI))).
Proof. literal. Qed.
Lemma op_10 b : Row b 10 4 (W 0) (Bin And (Reg RSI) (Imm 1)).
Proof. literal. Qed.
Lemma op_14 b : Row b 14 4 (W 0) (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof. literal. Qed.
Lemma op_18 b : Row b 18 5 (W 0) (Mov64 (Mem (slot RSP 8)) (RM (Reg R8))).
Proof. literal. Qed.
Lemma op_23 b : Row b 23 7 (W 0) (Mov64 (Reg RAX) (Imm 34)).
Proof. literal. Qed.
Lemma op_30 b : Row b 30 4 (W 0) (Bin Add (Reg RAX) (RM (Mem (slot RSP 0)))).
Proof. literal. Qed.
Lemma op_34 b : Row b 34 7 (W 0) (Cmp (Reg RAX) (RM (Mem (slot R15 2936)))).
Proof. literal. Qed.
Lemma op_41 b : Row b 41 6 (pinErrorPC b) (JumpIf CAE EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 41) 6) (W (-486332))) (pinErrorPC b)
    then Some ((JumpIf CAE EmptyString),6%nat) else None) = Some ((JumpIf CAE EmptyString),6%nat)).
  assert (Hit : add (offset (pushPC b 41) 6) (W (-486332)) = (pinErrorPC b)).
  { rewrite displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_47 b : Row b 47 8 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RAX,Sc8)) 43072)))).
Proof. literal. Qed.
Lemma op_55 b : Row b 55 5 (W 0) (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_60 b : Row b 60 9 (W 0) (Cmp (Mem (slot RSP 16)) (Imm 67108864)).
Proof. literal. Qed.
Lemma op_69 b : Row b 69 6 (pinErrorPC b) (JumpIf CAE EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 69) 6) (W (-486360))) (pinErrorPC b)
    then Some ((JumpIf CAE EmptyString),6%nat) else None) = Some ((JumpIf CAE EmptyString),6%nat)).
  assert (Hit : add (offset (pushPC b 69) 6) (W (-486360)) = (pinErrorPC b)).
  { rewrite displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_75 b : Row b 75 8 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2000)))).
Proof. literal. Qed.
Lemma op_83 b : Row b 83 5 (W 0) (Cmp (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_88 b : Row b 88 2 (pushPC b 107) (JumpIf CA EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 88) 2) (W (17))) (pushPC b 107)
    then Some ((JumpIf CA EmptyString),2%nat) else None) = Some ((JumpIf CA EmptyString),2%nat)).
  assert (Hit : add (offset (pushPC b 88) 2) (W (17)) = (pushPC b 107)).
  { rewrite displacement, pc_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_107 b : Row b 107 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_112 b : Row b 112 5 (W 0) (Mov64 (Mem (slot RSP 24)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_117 b : Row b 117 8 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. literal. Qed.
Lemma op_125 b : Row b 125 3 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RAX 0)))).
Proof. literal. Qed.
Lemma op_128 b : Row b 128 5 (W 0) (Mov64 (Mem (slot RSP 40)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_133 b : Row b 133 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. literal. Qed.
Lemma op_138 b : Row b 138 8 (W 0) (Cmp (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2000)))).
Proof. literal. Qed.
Lemma op_146 b : Row b 146 6 (pinErrorPC b) (JumpIf CAE EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 146) 6) (W (-486437))) (pinErrorPC b)
    then Some ((JumpIf CAE EmptyString),6%nat) else None) = Some ((JumpIf CAE EmptyString),6%nat)).
  assert (Hit : add (offset (pushPC b 146) 6) (W (-486437)) = (pinErrorPC b)).
  { rewrite displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_152 b : Row b 152 8 (W 0) (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 536)))).
Proof. literal. Qed.
Lemma op_160 b : Row b 160 8 (W 0) (Mov64 (Mem (Addr RCX (Some (RAX,Sc8)) 0)) (Imm 0)).
Proof. literal. Qed.
Lemma op_168 b : Row b 168 7 (W 0) (Mov64 (Reg R10) (Imm 0)).
Proof. literal. Qed.
Lemma op_175 b : Row b 175 8 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. literal. Qed.
Lemma op_183 b : Row b 183 4 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RAX 8)))).
Proof. literal. Qed.
Lemma op_187 b : Row b 187 4 (W 0) (Bin Add (Reg RAX) (Imm 2)).
Proof. literal. Qed.
Lemma op_191 b : Row b 191 5 (W 0) (Mov64 (Mem (slot RSP 56)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_196 b : Row b 196 7 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot R15 43568)))).
Proof. literal. Qed.
Lemma op_203 b : Row b 203 5 (W 0) (IMul RAX (RM (Mem (slot RSP 0)))).
Proof. literal. Qed.
Lemma op_208 b : Row b 208 5 (W 0) (Bin Add (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_213 b : Row b 213 4 (W 0) (Bin Add (Reg RAX) (Imm 1)).
Proof. literal. Qed.
Lemma op_217 b : Row b 217 5 (W 0) (Mov64 (Reg RCX) (RM (Mem (slot RSP 8)))).
Proof. literal. Qed.
Lemma op_222 b : Row b 222 3 (W 0) (Shift Shl (Reg RCX) (CImm 1)).
Proof. literal. Qed.
Lemma op_225 b : Row b 225 5 (W 0) (Bin Add (Reg RCX) (RM (Mem (slot RSP 56)))).
Proof. literal. Qed.
Lemma op_230 b : Row b 230 8 (W 0) (Cmp (Reg RCX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2016)))).
Proof. literal. Qed.
Lemma op_238 b : Row b 238 6 (pinErrorPC b) (JumpIf CAE EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 238) 6) (W (-486529))) (pinErrorPC b)
    then Some ((JumpIf CAE EmptyString),6%nat) else None) = Some ((JumpIf CAE EmptyString),6%nat)).
  assert (Hit : add (offset (pushPC b 238) 6) (W (-486529)) = (pinErrorPC b)).
  { rewrite displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_244 b : Row b 244 8 (W 0) (Mov64 (Reg RDX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. literal. Qed.
Lemma op_252 b : Row b 252 4 (W 0) (Mov64 (Mem (Addr RDX (Some (RCX,Sc8)) 0)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_256 b : Row b 256 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 8)))).
Proof. literal. Qed.
Lemma op_261 b : Row b 261 3 (W 0) (Shift Shl (Reg RAX) (CImm 1)).
Proof. literal. Qed.
Lemma op_264 b : Row b 264 5 (W 0) (Bin Add (Reg RAX) (RM (Mem (slot RSP 56)))).
Proof. literal. Qed.
Lemma op_269 b : Row b 269 4 (W 0) (Bin Add (Reg RAX) (Imm 1)).
Proof. literal. Qed.
Lemma op_273 b : Row b 273 8 (W 0) (Cmp (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2016)))).
Proof. literal. Qed.
Lemma op_281 b : Row b 281 6 (pinErrorPC b) (JumpIf CAE EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 281) 6) (W (-486572))) (pinErrorPC b)
    then Some ((JumpIf CAE EmptyString),6%nat) else None) = Some ((JumpIf CAE EmptyString),6%nat)).
  assert (Hit : add (offset (pushPC b 281) 6) (W (-486572)) = (pinErrorPC b)).
  { rewrite displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_287 b : Row b 287 8 (W 0) (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. literal. Qed.
Lemma op_295 b : Row b 295 4 (W 0) (Mov64 (Mem (Addr RCX (Some (RAX,Sc8)) 0)) (RM (Reg R10))).
Proof. literal. Qed.
Lemma op_299 b : Row b 299 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_304 b : Row b 304 4 (W 0) (Bin Add (Reg RAX) (Imm 1)).
Proof. literal. Qed.
Lemma op_308 b : Row b 308 4 (W 0) (Mov64 (Reg RCX) (RM (Mem (slot RSP 0)))).
Proof. literal. Qed.
Lemma op_312 b : Row b 312 4 (W 0) (Bin And (Reg RCX) (Imm 1)).
Proof. literal. Qed.
Lemma op_316 b : Row b 316 4 (W 0) (Bin Add (Reg RCX) (Imm 34)).
Proof. literal. Qed.
Lemma op_320 b : Row b 320 8 (W 0) (Mov64 (Mem (Addr R15 (Some (RCX,Sc8)) 43072)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_328 b : Row b 328 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 40)))).
Proof. literal. Qed.
Lemma op_333 b : Row b 333 4 (W 0) (Bin Add (Reg RAX) (Imm 8)).
Proof. literal. Qed.
Lemma op_337 b : Row b 337 4 (W 0) (IMul RAX (Imm 3)).
Proof. literal. Qed.
Lemma op_341 b : Row b 341 5 (W 0) (Mov64 (Reg RCX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_346 b : Row b 346 4 (W 0) (Bin Add (Reg RCX) (Imm 1)).
Proof. literal. Qed.
Lemma op_350 b : Row b 350 4 (W 0) (Shift Shl (Reg RCX) (CImm 2)).
Proof. literal. Qed.
Lemma op_354 b : Row b 354 3 (W 0) (Cmp (Reg RAX) (RM (Reg RCX))).
Proof. literal. Qed.
Lemma op_357 b : Row b 357 6 (pushPC b 2871) (JumpIf CAE EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 357) 6) (W (2508))) (pushPC b 2871)
    then Some ((JumpIf CAE EmptyString),6%nat) else None) = Some ((JumpIf CAE EmptyString),6%nat)).
  assert (Hit : add (offset (pushPC b 357) 6) (W (2508)) = (pushPC b 2871)).
  { rewrite displacement, pc_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_2871 b : Row b 2871 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_2876 b : Row b 2876 2 (pushPC b 2885) (Jump EmptyString).
Proof.
  split; [unfold PushRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (pushPC b 2876) 2) (W (7))) (pushPC b 2885)
    then Some ((Jump EmptyString),2%nat) else None) = Some ((Jump EmptyString),2%nat)).
  assert (Hit : add (offset (pushPC b 2876) 2) (W (7)) = (pushPC b 2885)).
  { rewrite displacement, pc_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_2885 b : Row b 2885 7 (W 0) (Bin Add (Reg RSP) (Imm 216)).
Proof. literal. Qed.
Lemma op_2892 b : Row b 2892 1 (W 0) Ret.
Proof. literal. Qed.

End X64NanonPushBytes.
