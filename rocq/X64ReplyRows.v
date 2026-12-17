(** Rebase two contiguous slices of the certified checker text.
    Rows 0065 [2456,2598) contain the four trampoline status paths
    and the common return. Rows 0043 [2500,2570) contain the driver
    from the phase-A return to its RET, including the phase-B CALL.
    This is numericExecute, so fetch always sees current memory. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64TextImage X64LinkedBlocks
  X64CheckModeBytes X64CheckerLink X64RomMappedChunk X64InternalImage X64ReservedRows
  AguaLCompilerLeaf AguaLCheckerImage X64MainMoves
  X64CheckerGroup000 X64CheckerSegment000
  X64CheckerGroup001 X64CheckerSegment001
  X64CheckerGroup002 X64CheckerSegment002
  X64CheckerGroup003 X64CheckerSegment003
  X64CheckerGroup004 X64CheckerSegment004
  X64CheckerGroup005 X64CheckerSegment005
  X64CheckerGroup006 X64CheckerSegment006.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64TextImage X64LinkedBlocks
  X64CheckModeBytes X64CheckerLink X64RomMappedChunk X64InternalImage X64ReservedRows
  AguaLCompilerLeaf AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyRows.

Definition seqPC b := W (b + 1587114).

Local Lemma transfer_here p i (width:nat) delta target (op:instruction) :
  add (offset (offset p i) width) (W delta) = target ->
  (if X64Words.eqb (add (offset (offset p i) width) (W delta)) target
     then Some (op,width) else None) = Some (op,width).
Proof.
  intro Same. rewrite Same, X64Words.eqb_refl. reflexivity.
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].

Definition replyStart b := W (b + 1763536).
Definition replyOctets : list Z :=
  [235;63;
   72;199;194;1;0;0;0;
   235;17;
   72;199;195;0;0;0;0;
   72;137;216;
   72;199;194;2;0;0;0;
   72;137;236;
   65;95;
   73;139;159;8;168;0;0;
   77;139;167;16;168;0;0;
   77;139;175;24;168;0;0;
   77;139;191;0;168;0;0;
   65;94;
   93;
   195;
   72;199;199;0;0;0;0;
   73;199;192;0;0;0;0;
   73;199;193;0;0;0;0;
   73;199;194;0;0;0;0;
   73;199;195;0;0;0;0;
   73;199;135;136;167;0;0;0;0;0;0;
   73;199;135;144;167;0;0;0;0;0;0;
   73;199;135;152;167;0;0;0;0;0;0;
   72;199;194;0;0;0;0;
   235;142].

Local Opaque imageBytes blockBytes.
Theorem reply_chunk b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1761080+b)) (blockBytes X64CheckerBytes0065.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group005 (advance group004 (advance group003 (advance group002 (advance group001 (advance group000 Present)))))) as Group.
  clear Present. rename Group into Present.
  unfold blocks006 in Present. cbn [app] in Present.
  pose proof (advance_one one0060 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0061 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0062 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0063 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0064 Present) as Tail. clear Present. rename Tail into Present.
  exact (first _ _ _ _ _ Present).
Qed.
Local Transparent blockBytes.

Lemma reply_piece :
  firstn 142 (skipn 2456 (blockBytes X64CheckerBytes0065.linkedBlock)) = map B replyOctets.
Proof.
  change (firstn 142 (skipn 2456 (List.concat X64CheckerBytes0065.rows)) = map B replyOctets).
  vm_compute. reflexivity.
Qed.
Lemma reply_slice b : LinkedSlice b (replyStart b) replyOctets.
Proof.
  intros m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 2456 142 (reply_chunk b m Text)) as Part.
  assert (Start : offset (W (1761080+b)) 2456 = replyStart b).
  { unfold replyStart, offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, reply_piece in Part. exact Part.
Qed.

Lemma reply_0 b : ReservedRow (replyStart b) replyOctets 0 2 (offset (replyStart b) 65)
    (Jump EmptyString).
Proof.
  shape. refine (transfer_here (replyStart b) 0 2 (63) (offset (replyStart b) 65) (Jump EmptyString) _).
  unfold replyStart. rewrite reserved_relative. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma reply_2 b : ReservedRow (replyStart b) replyOctets 2 7 (W 0)
    (Mov64 (Reg RDX) (Imm 1)).
Proof. shape. reflexivity. Qed.

Lemma reply_9 b : ReservedRow (replyStart b) replyOctets 9 2 (offset (replyStart b) 28)
    (Jump EmptyString).
Proof.
  shape. refine (transfer_here (replyStart b) 9 2 (17) (offset (replyStart b) 28) (Jump EmptyString) _).
  unfold replyStart. rewrite reserved_relative. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma reply_11 b : ReservedRow (replyStart b) replyOctets 11 7 (W 0)
    (Mov64 (Reg RBX) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_18 b : ReservedRow (replyStart b) replyOctets 18 3 (W 0)
    (Mov64 (Reg RAX) (RM (Reg RBX))).
Proof. shape. reflexivity. Qed.

Lemma reply_21 b : ReservedRow (replyStart b) replyOctets 21 7 (W 0)
    (Mov64 (Reg RDX) (Imm 2)).
Proof. shape. reflexivity. Qed.

Lemma reply_28 b : ReservedRow (replyStart b) replyOctets 28 3 (W 0)
    (Mov64 (Reg RSP) (RM (Reg RBP))).
Proof. shape. reflexivity. Qed.

Lemma reply_31 b : ReservedRow (replyStart b) replyOctets 31 2 (W 0)
    (Pop (Reg R15)).
Proof. shape. reflexivity. Qed.

Lemma reply_33 b : ReservedRow (replyStart b) replyOctets 33 7 (W 0)
    (Mov64 (Reg RBX) (RM (Mem (slot R15 43016)))).
Proof. shape. reflexivity. Qed.

Lemma reply_40 b : ReservedRow (replyStart b) replyOctets 40 7 (W 0)
    (Mov64 (Reg R12) (RM (Mem (slot R15 43024)))).
Proof. shape. reflexivity. Qed.

Lemma reply_47 b : ReservedRow (replyStart b) replyOctets 47 7 (W 0)
    (Mov64 (Reg R13) (RM (Mem (slot R15 43032)))).
Proof. shape. reflexivity. Qed.

Lemma reply_54 b : ReservedRow (replyStart b) replyOctets 54 7 (W 0)
    (Mov64 (Reg R15) (RM (Mem (slot R15 43008)))).
Proof. shape. reflexivity. Qed.

Lemma reply_61 b : ReservedRow (replyStart b) replyOctets 61 2 (W 0)
    (Pop (Reg R14)).
Proof. shape. reflexivity. Qed.

Lemma reply_63 b : ReservedRow (replyStart b) replyOctets 63 1 (W 0)
    (Pop (Reg RBP)).
Proof. shape. reflexivity. Qed.

Lemma reply_64 b : ReservedRow (replyStart b) replyOctets 64 1 (W 0)
    (Ret).
Proof. shape. reflexivity. Qed.

Lemma reply_65 b : ReservedRow (replyStart b) replyOctets 65 7 (W 0)
    (Mov64 (Reg RDI) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_72 b : ReservedRow (replyStart b) replyOctets 72 7 (W 0)
    (Mov64 (Reg R8) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_79 b : ReservedRow (replyStart b) replyOctets 79 7 (W 0)
    (Mov64 (Reg R9) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_86 b : ReservedRow (replyStart b) replyOctets 86 7 (W 0)
    (Mov64 (Reg R10) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_93 b : ReservedRow (replyStart b) replyOctets 93 7 (W 0)
    (Mov64 (Reg R11) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_100 b : ReservedRow (replyStart b) replyOctets 100 11 (W 0)
    (Mov64 (Mem (slot R15 42888)) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_111 b : ReservedRow (replyStart b) replyOctets 111 11 (W 0)
    (Mov64 (Mem (slot R15 42896)) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_122 b : ReservedRow (replyStart b) replyOctets 122 11 (W 0)
    (Mov64 (Mem (slot R15 42904)) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_133 b : ReservedRow (replyStart b) replyOctets 133 7 (W 0)
    (Mov64 (Reg RDX) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma reply_140 b : ReservedRow (replyStart b) replyOctets 140 2 (offset (replyStart b) 28)
    (Jump EmptyString).
Proof.
  shape. refine (transfer_here (replyStart b) 140 2 (-114) (offset (replyStart b) 28) (Jump EmptyString) _).
  unfold replyStart. rewrite reserved_relative. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Definition routeStart b := W (b + 1675117).
Definition routeOctets : list Z :=
  [72;131;250;0;
   117;36;
   72;185;0;0;0;0;0;0;0;128;
   72;57;200;
   114;21;
   72;41;200;
   72;137;194;
   72;199;198;0;0;0;0;
   77;137;248;
   232;19;168;254;255;
   72;137;193;
   72;184;0;0;0;0;176;5;0;0;
   76;1;248;
   72;139;112;8;
   76;139;56;
   72;137;200;
   86;
   195].

Local Opaque imageBytes blockBytes.
Theorem route_chunk b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1672617+b)) (blockBytes X64CheckerBytes0043.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group003 (advance group002 (advance group001 (advance group000 Present)))) as Group.
  clear Present. rename Group into Present.
  unfold blocks004 in Present. cbn [app] in Present.
  pose proof (advance_one one0040 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0041 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0042 Present) as Tail. clear Present. rename Tail into Present.
  exact (first _ _ _ _ _ Present).
Qed.
Local Transparent blockBytes.

Lemma route_piece :
  firstn 70 (skipn 2500 (blockBytes X64CheckerBytes0043.linkedBlock)) = map B routeOctets.
Proof.
  change (firstn 70 (skipn 2500 (List.concat X64CheckerBytes0043.rows)) = map B routeOctets).
  vm_compute. reflexivity.
Qed.
Lemma route_slice b : LinkedSlice b (routeStart b) routeOctets.
Proof.
  intros m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 2500 70 (route_chunk b m Text)) as Part.
  assert (Start : offset (W (1672617+b)) 2500 = routeStart b).
  { unfold routeStart, offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, route_piece in Part. exact Part.
Qed.

Lemma route_0 b : ReservedRow (routeStart b) routeOctets 0 4 (W 0)
    (Cmp (Reg RDX) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma route_4 b : ReservedRow (routeStart b) routeOctets 4 2 (offset (routeStart b) 42)
    (JumpIf CNE EmptyString).
Proof.
  shape. refine (transfer_here (routeStart b) 4 2 (36) (offset (routeStart b) 42) (JumpIf CNE EmptyString) _).
  unfold routeStart. rewrite reserved_relative. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma route_6 b : ReservedRow (routeStart b) routeOctets 6 10 (W 0)
    (Mov64 (Reg RCX) (Imm (-9223372036854775808))).
Proof. shape. reflexivity. Qed.

Lemma route_16 b : ReservedRow (routeStart b) routeOctets 16 3 (W 0)
    (Cmp (Reg RAX) (RM (Reg RCX))).
Proof. shape. reflexivity. Qed.

Lemma route_19 b : ReservedRow (routeStart b) routeOctets 19 2 (offset (routeStart b) 42)
    (JumpIf CB EmptyString).
Proof.
  shape. refine (transfer_here (routeStart b) 19 2 (21) (offset (routeStart b) 42) (JumpIf CB EmptyString) _).
  unfold routeStart. rewrite reserved_relative. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma route_21 b : ReservedRow (routeStart b) routeOctets 21 3 (W 0)
    (Bin Sub (Reg RAX) (RM (Reg RCX))).
Proof. shape. reflexivity. Qed.

Lemma route_24 b : ReservedRow (routeStart b) routeOctets 24 3 (W 0)
    (Mov64 (Reg RDX) (RM (Reg RAX))).
Proof. shape. reflexivity. Qed.

Lemma route_27 b : ReservedRow (routeStart b) routeOctets 27 7 (W 0)
    (Mov64 (Reg RSI) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma route_34 b : ReservedRow (routeStart b) routeOctets 34 3 (W 0)
    (Mov64 (Reg R8) (RM (Reg R15))).
Proof. shape. reflexivity. Qed.

Lemma route_37 b : ReservedRow (routeStart b) routeOctets 37 5 (seqPC b)
    (Call EmptyString).
Proof.
  shape. refine (transfer_here (routeStart b) 37 5 (-88045) (seqPC b) (Call EmptyString) _).
  unfold routeStart, seqPC. rewrite reserved_relative. f_equal. lia.
Qed.

Lemma route_42 b : ReservedRow (routeStart b) routeOctets 42 3 (W 0)
    (Mov64 (Reg RCX) (RM (Reg RAX))).
Proof. shape. reflexivity. Qed.

Lemma route_45 b : ReservedRow (routeStart b) routeOctets 45 10 (W 0)
    (Mov64 (Reg RAX) (Imm 6253472382976)).
Proof. shape. reflexivity. Qed.

Lemma route_55 b : ReservedRow (routeStart b) routeOctets 55 3 (W 0)
    (Bin Add (Reg RAX) (RM (Reg R15))).
Proof. shape. reflexivity. Qed.

Lemma route_58 b : ReservedRow (routeStart b) routeOctets 58 4 (W 0)
    (Mov64 (Reg RSI) (RM (Mem (slot RAX 8)))).
Proof. shape. reflexivity. Qed.

Lemma route_62 b : ReservedRow (routeStart b) routeOctets 62 3 (W 0)
    (Mov64 (Reg R15) (RM (Mem (slot RAX 0)))).
Proof. shape. reflexivity. Qed.

Lemma route_65 b : ReservedRow (routeStart b) routeOctets 65 3 (W 0)
    (Mov64 (Reg RAX) (RM (Reg RCX))).
Proof. shape. reflexivity. Qed.

Lemma route_68 b : ReservedRow (routeStart b) routeOctets 68 1 (W 0)
    (Push (RM (Reg RSI))).
Proof. shape. reflexivity. Qed.

Lemma route_69 b : ReservedRow (routeStart b) routeOctets 69 1 (W 0)
    (Ret).
Proof. shape. reflexivity. Qed.

Definition Direct n u v :=
  forall bits, drive numericExecute n u bits = Some (v,bits).

Lemma direct_more n m u v w :
  Direct n u v -> Direct m v w -> Direct (n+m) u w.
Proof.
  intros First Last bits.
  exact (X64MainMoves.drive_more numericExecute n m u bits v bits w bits (First bits) (Last bits)).
Qed.

Definition Effect d target next op :=
  interp (fun _ => target) next op d (fun t => Done (State t next))
    (fun a t => Done (State t a)).

Lemma direct_row {p xs i width target op n} d final :
  ReservedRow p xs i width target op -> Slice p xs (dmem d) ->
  (forall bits,
    match choose (Effect d target (offset p (i+width)) op) bits with
    | Some (t,rest) => drive numericExecute n t rest
    | None => None
    end = Some (final,bits)) ->
  Direct (Datatypes.S n) (State d (offset p i)) final.
Proof.
  intros [Size [Width Dec]] Image Next bits.
  assert (Bytes : BytesAt (dmem d) (offset p i) (rowPiece xs i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (match choose (numericExecute (State d (offset p i))) bits with
          | Some (t,more) => drive numericExecute n t more
          | None => None
          end = Some (final,bits)).
  unfold numericExecute at 1. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target), offset_add.
  exact (Next bits).
Qed.
Lemma direct_step {p xs i width target op n final} d next :
  ReservedRow p xs i width target op -> Slice p xs (dmem d) ->
  (forall bits, choose (Effect d target (offset p (i+width)) op) bits =
     Some (next,bits)) ->
  Direct n next final ->
  Direct (Datatypes.S n) (State d (offset p i)) final.
Proof.
  intros Row Code Step More. apply (direct_row d final Row Code).
  intro bits. rewrite Step. exact (More bits).
Qed.

Lemma direct_end v : Direct 0 v v.
Proof. intro bits. reflexivity. Qed.
End X64ReplyRows.
