(** Fast.scanLineFwd's indexed newline/incomplete-tail protocol.  The loop
    premise is the exact both-outcome line-loop refinement, not a success oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorLineForward.
Definition eraseLine(b:Bytes)(r:Result LineRec):NRes(LineRec*option Bytes):=
 match r with
 |Failure tag position=>err tag(skipn position b)
 |Success value 0=>ok(value,None)[]
 |Success value(S n)=>ok(value,Some(skipn(S n)b))(skipn(S n)b)end.
Definition finish(b:Bytes)(value:LineRec)(j:nat):Result LineRec:=
 let p:=ScanCursor.skipWs b j in
 if ScanCursor.byteAt b p=?10 then Success value(p+1)
 else if length b<=?p then Success value 0 else Failure trailing p.
Definition scanLineFwd(loop:Bytes->nat->Result LineRec)(b:Bytes)(i:nat):Result LineRec:=
 let s:=ScanCursor.skipWs b i in
 if ScanCursor.byteAt b s=?10 then Success LRBlank(s+1)
 else if length b<=?s then Success LRBlank 0
 else if negb(ScanCursor.byteAt b s=?123)then Failure expectedObject s else
 match loop b(s+1)with
 |Failure tag position=>Failure tag position
 |Success value j=>finish b value j end.
Definition tailList(value:LineRec)(l:Bytes):NRes(LineRec*option Bytes):=
 match l with
 |10::rest=>ok(value,Some rest)rest|[]=>ok(value,None)[]|l3=>err trailing l3 end.
Definition finishList(value:LineRec)(l:Bytes):=tailList value(Scan.dropWhile Scan.isWs l).
Definition bodyList(l:Bytes):NRes(LineRec*option Bytes):=
 match Scan.run Scan.lineStep l(Scan.mkLineState true None LPAbsent)with
 |err tag rest=>err tag rest|ok value rest=>finishList value rest end.
Definition headList(l:Bytes):NRes(LineRec*option Bytes):=
 match l with
 |[]=>ok(LRBlank,None)[]|10::rest=>ok(LRBlank,Some rest)rest
 |123::rest=>bodyList rest|l1=>err expectedObject l1 end.
Lemma naiveLine_head:forall l,Scan.naiveLine l=headList(Scan.dropWhile Scan.isWs l).
Proof.
 intro l;unfold Scan.naiveLine;destruct(Scan.dropWhile Scan.isWs l)as[|c rest];[reflexivity|].
 do 123(destruct c as[|c];[reflexivity|]);destruct c;try reflexivity.
 cbn[headList];unfold bodyList;destruct(Scan.run Scan.lineStep rest(Scan.mkLineState true None LPAbsent))as[value remainder|tag leftover];[|reflexivity].
 unfold finishList,tailList;destruct(Scan.dropWhile Scan.isWs remainder)as[|x tail];[reflexivity|].
 do 10(destruct x as[|x];[reflexivity|]);destruct x;reflexivity.
Qed.
Lemma tail_cons:forall value c rest,tailList value(c::rest)=
 if c=?10 then ok(value,Some rest)rest else err trailing(c::rest).
Proof. intros value c rest;do 10(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Lemma head_cons:forall c rest,headList(c::rest)=
 if c=?10 then ok(LRBlank,Some rest)rest else
 if c=?123 then bodyList rest else err expectedObject(c::rest).
Proof. intros c rest;do 123(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Lemma empty_suffix:forall b i,skipn i b=[]->ScanCursor.byteAt b i=0/\length b<=i.
Proof.
 intros b i ended;assert(size:length b<=i).
 {pose proof(f_equal(@length nat)ended)as H;rewrite length_skipn in H;cbn in H;lia. }
 split;[unfold ScanCursor.byteAt;apply nth_overflow|];assumption.
Qed.
Lemma nonempty_suffix:forall (b:Bytes) i c rest,skipn i b=c::rest->i<length b.
Proof. intros b i c rest present;pose proof(f_equal(@length nat)present)as H;rewrite length_skipn in H;cbn in H;lia. Qed.
Theorem finish_refines:forall b value j,eraseLine b(finish b value j)=finishList value(skipn j b).
Proof.
 intros b value j;unfold finish,finishList;unfold ScanCursor.skipWs;rewrite <-ScanCursor.skip_suffix.
 set(p:=ScanCursor.skip Scan.isWs b j).
 destruct(skipn p b)as[|c rest]eqn:tail.
 - destruct(empty_suffix b p tail)as[head size];rewrite head;cbn[Nat.eqb].
   assert(ended:(length b<=?p)=true)by(apply Nat.leb_le;assumption);rewrite ended;reflexivity.
 - rewrite tail_cons;destruct(ScanCursor.suffix_head b p c rest tail)as[head rest_eq].
   pose proof(nonempty_suffix b p c rest tail)as size.
   rewrite head;destruct(c=?10)eqn:newline.
   + rewrite Nat.add_1_r;cbn[eraseLine];rewrite rest_eq;reflexivity.
   + assert(ended:(length b<=?p)=false)by(apply Nat.leb_gt;assumption);rewrite ended;cbn[eraseLine];rewrite tail;reflexivity.
Qed.
Theorem refines:forall loop,
 (forall b i,erase b(loop b i)=Scan.run Scan.lineStep(skipn i b)(Scan.mkLineState true None LPAbsent))->
 forall b i,eraseLine b(scanLineFwd loop b i)=Scan.naiveLine(skipn i b).
Proof.
 intros loop loop_read b i.
 rewrite naiveLine_head.
 unfold scanLineFwd,ScanCursor.skipWs;rewrite <-ScanCursor.skip_suffix.
 set(s:=ScanCursor.skip Scan.isWs b i).
 destruct(skipn s b)as[|c rest]eqn:suffix.
 - destruct(empty_suffix b s suffix)as[head size];rewrite head;cbn[Nat.eqb].
   assert(ended:(length b<=?s)=true)by(apply Nat.leb_le;assumption);rewrite ended;reflexivity.
 - rewrite head_cons;destruct(ScanCursor.suffix_head b s c rest suffix)as[head rest_eq].
   pose proof(nonempty_suffix b s c rest suffix)as size;rewrite head.
   destruct(c=?10)eqn:newline.
   + rewrite Nat.add_1_r;cbn[eraseLine];rewrite rest_eq;reflexivity.
   + assert(ended:(length b<=?s)=false)by(apply Nat.leb_gt;assumption);rewrite ended.
     destruct(c=?123)eqn:object;cbn[negb].
     * rewrite Nat.add_1_r;unfold bodyList;rewrite <-rest_eq,<-loop_read.
       destruct(loop b(S s));cbn[erase];[apply finish_refines|reflexivity].
     * cbn[eraseLine];rewrite suffix;reflexivity.
Qed.
End ScanCursorLineForward.
Print Assumptions ScanCursorLineForward.refines.
