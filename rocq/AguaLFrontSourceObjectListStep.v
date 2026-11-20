(** Every actual object-list iteration follows the direct source list step,
    including child failure, malformed punctuation and trailing commas. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontObjectListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel
 AguaLFrontSourceObjectListState AguaLFrontSourceSubEnd ScanTypes Scan ScanCursor ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontObjectListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel
 AguaLFrontSourceObjectListState AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectListStep.
Local Opaque word byte U W B UB add eqb.
Theorem object_list_step_source A m value reader s i(acc:list A)want q t:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->ObjectReaderSource A m value reader->
 ObjectListFrame m i(List.length acc)want s->(List.length acc<=i<List.length(frontInput m))%nat->
 objectListIterationModel value s=(q,t)->
 ObjectSourcePost A m(objectSourceNext A reader(frontInput m)i acc want)q t.
Proof.
 intros Size Reader Frame Bounds Run;pose proof Frame as Saved;destruct Saved as[Heap Cursor Count Want].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 unfold objectListIterationModel in Run;rewrite Heap,Cursor,natural_byte_word in Run by lia.
 set(c:=ScanCursor.byteAt(frontInput m)i)in *.
 set(ready:=setLoc s 3(W(Z.of_nat c)))in *.
 assert(ReadyFrame:ObjectListFrame m i(List.length acc)want ready)by(apply object_frame_byte;exact Frame).
 assert(ReadyHeap:heap ready=m)by exact Heap.
 assert(ReadyCursor:locals ready 0%nat=W(Z.of_nat i))by exact Cursor.
 assert(ReadyCount:locals ready 1%nat=W(Z.of_nat(List.length acc)))by exact Count.
 assert(ReadyWant:locals ready 2%nat=wantWord want)by exact Want.
 assert(Byte:Z.of_nat c<wordModulus)by apply natural_byte_bound.
 unfold objectListCasesModel in Run;change(locals ready 3%nat)with(W(Z.of_nat c))in Run.
 unfold objectSourceNext;assert(Inside:Nat.ltb i(List.length(frontInput m))=true)by(apply Nat.ltb_lt;lia).
 rewrite Inside;fold c.
 change(W 32)with(W(Z.of_nat 32))in Run;change(W 9)with(W(Z.of_nat 9))in Run;
 change(W 13)with(W(Z.of_nat 13))in Run;change(W 93)with(W(Z.of_nat 93))in Run;
 change(W 44)with(W(Z.of_nat 44))in Run;change(W 123)with(W(Z.of_nat 123))in Run.
 repeat rewrite natural_words_eq in Run by(unfold wordModulus in *;lia).
 unfold Scan.isWs;fold c;rewrite <-orb_assoc.
 destruct(Nat.eqb c 32||(Nat.eqb c 9||Nat.eqb c 13)).
 - inversion Run;subst q t;split;[reflexivity|exact(object_frame_increment m i(List.length acc)want ready ReadyFrame)].
 - destruct(Nat.eqb c 93).
   + rewrite ReadyWant,ReadyCount,ReadyCursor,want_word_nonzero in Run.
     change(W 0)with(W(Z.of_nat 0))in Run;rewrite natural_words_eq in Run by lia.
     rewrite natural_increment in Run;destruct(want&&negb(Nat.eqb(List.length acc)0));inversion Run;reflexivity.
   + destruct(Nat.eqb c 44).
     * rewrite ReadyWant,want_word_nonzero in Run;destruct want;inversion Run;subst q t;
       [reflexivity|split;[reflexivity|exact(object_frame_comma m i(List.length acc)false ready ReadyFrame)]].
     * destruct(Nat.eqb c 123);[|inversion Run;reflexivity].
       unfold objectListElementModel in Run;rewrite ReadyWant,want_word_zero in Run.
       destruct want;cbn[negb]in *;[|inversion Run;reflexivity].
       destruct(Reader i ltac:(lia))as[Child EndBound];rewrite ReadyHeap,ReadyCursor,Child in Run.
       destruct(reader(frontInput m)i)as[item endpoint|tag error]eqn:Read.
       -- cbn[readerEnd]in Run,EndBound.
          change(W 0)with(W(Z.of_nat 0))in Run;rewrite natural_words_eq in Run by lia.
          destruct(Nat.eqb endpoint 0)eqn:Zero.
          ++ apply Nat.eqb_eq in Zero;subst endpoint;inversion Run;reflexivity.
          ++ rewrite !word_constant_value in Run by lia;rewrite natural_leb in Run.
             destruct(Nat.ltb i endpoint)eqn:Progress.
             ** apply Nat.ltb_lt in Progress;assert(Advance:Nat.leb endpoint i=false)by(apply Nat.leb_gt;lia).
                rewrite Advance in Run;inversion Run;subst q t;split;[reflexivity|exact(object_frame_child m i(List.length acc)true ready endpoint ReadyFrame)].
             ** apply Nat.ltb_ge in Progress;assert(Advance:Nat.leb endpoint i=true)by(apply Nat.leb_le;lia).
                rewrite Advance in Run;inversion Run;reflexivity.
       -- cbn[readerEnd]in Run;rewrite eqb_refl in Run;inversion Run;reflexivity.
Qed.
End AguaLFrontSourceObjectListStep.
Print Assumptions AguaLFrontSourceObjectListStep.object_list_step_source.
