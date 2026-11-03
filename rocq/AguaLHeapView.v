(** Finite-array representation used by expression/statement simulations.
    The world records physical array bases; all contents and descriptors are
    checked by ordinary byte-memory equations, with explicit frame laws. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLArrayMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames
  AguaLCompilerLeaf AguaLCompileExpr AguaLArrayMemory.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLHeapView.
Record world := World {
  byteBase : nat -> word;
  wordBase : AguaL.tiered -> word
}.
Definition descriptor d off := addr d (slot R15 off).
Definition wordSafe A a := forall i,(i<8)%nat -> ~A (offset a i).
Definition bytesSafe A (xs : list byte) bp := forall j,(j<List.length xs)%nat -> ~A (offset bp j).
Definition wordsSafe A (xs : list word) bp := forall j,(j<List.length xs)%nat -> wordSafe A (offset bp (8*j)).
Record ByteFacts ctx w l d a : Prop := {
  byteLengthFits : Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))<wordModulus;
  byteLengthReads : load 8 (dmem d) (descriptor d (bytesLength ctx a))=
    Some (Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)));
  byteBaseReads : load 8 (dmem d) (descriptor d (bytesBase ctx a))=Some (U (byteBase w a));
  byteContents : BytesAt (dmem d) (AguaL.bytes (AguaL.heap l) a) (byteBase w a)
}.
Definition ByteSafe ctx w l d a A :=
  wordSafe A (descriptor d (bytesLength ctx a)) /\
  wordSafe A (descriptor d (bytesBase ctx a)) /\
  bytesSafe A (AguaL.bytes (AguaL.heap l) a) (byteBase w a).
Record WordFacts ctx w l d a : Prop := {
  wordLengthFits : 8*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))<=wordModulus;
  wordLengthReads : load 8 (dmem d) (descriptor d (wordsLength ctx a))=
    Some (Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)));
  halfLengthReads : load 8 (dmem d) (descriptor d (halvesLength ctx a))=
    Some (2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)));
  wordBaseReads : load 8 (dmem d) (descriptor d (wordsBase ctx a))=Some (U (wordBase w a));
  wordContents : WordsAt (dmem d) (AguaL.words (AguaL.heap l) a) (wordBase w a)
}.
Definition WordSafe ctx w l d a A :=
  wordSafe A (descriptor d (wordsLength ctx a)) /\
  wordSafe A (descriptor d (halvesLength ctx a)) /\
  wordSafe A (descriptor d (wordsBase ctx a)) /\
  wordsSafe A (AguaL.words (AguaL.heap l) a) (wordBase w a).
Definition RomFacts ctx d xs :=
  Z.of_nat (List.length xs)<wordModulus /\ BytesAt (dmem d) xs (descriptor d (romOffset ctx xs)).
Definition RomSafe ctx d xs A := bytesSafe A xs (descriptor d (romOffset ctx xs)).
Definition SourceFacts ctx w l d s := match s with
  | AguaL.ArrBytes a=>ByteFacts ctx w l d a | AguaL.RomBytes xs=>RomFacts ctx d xs end.
Definition SourceSafe ctx w l d s A := match s with
  | AguaL.ArrBytes a=>ByteSafe ctx w l d a A | AguaL.RomBytes xs=>RomSafe ctx d xs A end.

Lemma descriptor_frame A d t off : Frame A d t -> descriptor t off=descriptor d off.
Proof. intro F; unfold descriptor,addr,slot; cbn [base index displacement]; now rewrite (frame_r15 F). Qed.
Lemma descriptor_read_frame A d t off : Frame A d t -> wordSafe A (descriptor d off) ->
  load 8 (dmem t) (descriptor t off)=load 8 (dmem d) (descriptor d off).
Proof. intros F S; rewrite (descriptor_frame off F); apply (@frame_load A d t (descriptor d off) 8 F S). Qed.
Lemma bytes_frame A d t xs bp : Frame A d t -> bytesSafe A xs bp ->
  BytesAt (dmem d) xs bp -> BytesAt (dmem t) xs bp.
Proof.
  intros F S B j v H; rewrite (frame_memory F).
  - apply B,H.
  - apply S; apply nth_error_Some; rewrite H; discriminate.
Qed.
Lemma words_frame A d t xs bp : Frame A d t -> wordsSafe A xs bp ->
  WordsAt (dmem d) xs bp -> WordsAt (dmem t) xs bp.
Proof.
  intros F S B j v H; rewrite (@frame_load A d t (offset bp (8*j)) 8 F).
  - apply B,H.
  - apply S; apply nth_error_Some; rewrite H; discriminate.
Qed.
Theorem byteFacts_frame ctx w l d t a A : ByteFacts ctx w l d a -> ByteSafe ctx w l d a A ->
  Frame A d t -> ByteFacts ctx w l t a.
Proof.
  intros [Fit Len Base Data] [SL [SB SD]] F; constructor; [exact Fit| | |].
  - rewrite (descriptor_read_frame F SL); exact Len.
  - rewrite (descriptor_read_frame F SB); exact Base.
  - eapply bytes_frame; eauto.
Qed.
Theorem wordFacts_frame ctx w l d t a A : WordFacts ctx w l d a -> WordSafe ctx w l d a A ->
  Frame A d t -> WordFacts ctx w l t a.
Proof.
  intros [Fit Len Half Base Data] [SL [SH [SB SD]]] F; constructor; [exact Fit| | | |].
  - rewrite (descriptor_read_frame F SL); exact Len.
  - rewrite (descriptor_read_frame F SH); exact Half.
  - rewrite (descriptor_read_frame F SB); exact Base.
  - eapply words_frame; eauto.
Qed.
Theorem romFacts_frame ctx d t xs A : RomFacts ctx d xs -> RomSafe ctx d xs A ->
  Frame A d t -> RomFacts ctx t xs.
Proof.
  intros [N B] S F; split; [exact N|]. rewrite (descriptor_frame _ F); eapply bytes_frame; eauto.
Qed.
Theorem sourceFacts_frame ctx w l d t s A : SourceFacts ctx w l d s -> SourceSafe ctx w l d s A ->
  Frame A d t -> SourceFacts ctx w l t s.
Proof. destruct s; [apply byteFacts_frame|apply romFacts_frame]. Qed.
Lemma byteSafe_frame ctx w l d t a A F : Frame F d t -> ByteSafe ctx w l d a A -> ByteSafe ctx w l t a A.
Proof. intro H; unfold ByteSafe; rewrite !(descriptor_frame _ H); auto. Qed.
Lemma wordSafe_frame ctx w l d t a A F : Frame F d t -> WordSafe ctx w l d a A -> WordSafe ctx w l t a A.
Proof. intro H; unfold WordSafe; rewrite !(descriptor_frame _ H); auto. Qed.
Lemma romSafe_frame ctx d t xs A F : Frame F d t -> RomSafe ctx d xs A -> RomSafe ctx t xs A.
Proof. intro H; unfold RomSafe; rewrite (descriptor_frame _ H); auto. Qed.
Lemma sourceSafe_frame ctx w l d t s A F : Frame F d t -> SourceSafe ctx w l d s A -> SourceSafe ctx w l t s A.
Proof. destruct s; [apply byteSafe_frame|apply romSafe_frame]. Qed.
Print Assumptions wordFacts_frame.
End AguaLHeapView.
