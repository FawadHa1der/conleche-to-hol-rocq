(** Exact source list execution is derived from the completed actual loop.
    The source accumulator count is bounded by consumed input throughout. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontObjectListCode AguaLFrontObjectListLoop
 AguaLFrontHasEscapeSlice AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel AguaLFrontSourceObjectListState
 AguaLFrontSourceObjectListStep AguaLFrontSourceSubEnd ScanTypes Scan ScanCursor ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontObjectListCode AguaLFrontObjectListLoop
 AguaLFrontHasEscapeSlice AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel AguaLFrontSourceObjectListState
 AguaLFrontSourceObjectListStep AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectListLoop.
Definition objectSignalEnd q:=match q with Returned values=>hd(W 0)values|_=>W 0 end.
Lemma object_source_more A m value reader i(acc:list A)want next values want':
 ObjectReaderSource A m value reader->(List.length acc<=i)%nat->
 objectSourceNext A reader(frontInput m)i acc want=ObjectMore next values want'->
 (i<next<=List.length(frontInput m))%nat/\(List.length values<=next)%nat.
Proof.
 intros Reader Count Step;unfold objectSourceNext in Step.
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt(frontInput m)i));[inversion Step;subst;split;lia|].
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)93);[discriminate|].
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)44);[destruct want;[discriminate|inversion Step;subst;split;lia]|].
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)123);[|discriminate];destruct want;cbn[negb]in Step;[|discriminate].
 destruct(Reader i ltac:(lia))as[Endpoint Bound].
 destruct(reader(frontInput m)i)as[item ending|tag error];[|discriminate];cbn[readerEnd]in Bound.
 destruct(Nat.ltb i ending)eqn:Progress;[|discriminate];apply Nat.ltb_lt in Progress.
 inversion Step;subst;cbn[length];split;lia.
Qed.
Local Opaque word byte U W objectListIterationModel.
Theorem object_list_fuel_source A m value reader count:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->ObjectReaderSource A m value reader->
 forall s i(acc:list A)want q last,
 ObjectListFrame m i(List.length acc)want s->Z.of_nat i<wordModulus->(List.length acc<=i)%nat->
 objectListFuel count value s=Some(q,last)->
 exists endpoint,objectSourceFuel A reader count(frontInput m)i acc want=Some endpoint/\objectSignalEnd q=W(Z.of_nat endpoint).
Proof.
 intros Size Reader;induction count as[|count IH];intros s i acc want q last Frame Index Count Run;[discriminate|].
 pose proof Frame as Saved;destruct Saved as[Heap Cursor Amount Want].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 cbn[objectListFuel]in Run;rewrite Heap,Cursor,input_length_word in Run by exact Size.
 rewrite word_constant_value in Run by lia;rewrite natural_ltb,<-Length in Run.
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside.
 - apply Nat.ltb_lt in Inside.
   destruct(objectListIterationModel value s)as[signal next]eqn:Step.
   pose proof(object_list_step_source A m value reader s i acc want signal next Size Reader Frame ltac:(lia)Step)as Post.
   cbn[objectSourceFuel];destruct(objectSourceNext A reader(frontInput m)i acc want)as[endpoint|ending values want']eqn:Source.
   + cbn[ObjectSourcePost]in Post;subst signal;inversion Run;exists endpoint;split;reflexivity.
   + destruct Post as[Signal Next];subst signal.
     destruct(object_source_more A m value reader i acc want ending values want' Reader Count Source)as[Bounds AmountBound].
     exact(IH next ending values want' q last Next ltac:(lia)AmountBound Run).
 - apply Nat.ltb_ge in Inside;inversion Run;exists 0%nat;split;[|reflexivity].
   cbn[objectSourceFuel];unfold objectSourceNext;assert(Outside:Nat.ltb i(List.length(frontInput m))=false)by(apply Nat.ltb_ge;lia).
   rewrite Outside;reflexivity.
Qed.
End AguaLFrontSourceObjectListLoop.
Print Assumptions AguaLFrontSourceObjectListLoop.object_list_fuel_source.
