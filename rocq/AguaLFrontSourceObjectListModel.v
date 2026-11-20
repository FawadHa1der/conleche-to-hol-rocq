(** Source list control retaining actual child payloads and errors. The
    endpoint readout discards payloads only after the source loop finishes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorList AguaLFrontSourceSubEnd.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceSubEnd.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectListModel.
Inductive ObjectSourceStep(A:Type):Type:=ObjectDone:nat->ObjectSourceStep A|ObjectMore:nat->list A->bool->ObjectSourceStep A.
Arguments ObjectDone{A} _.
Arguments ObjectMore{A} _ _ _.
Definition objectSourceNext A(reader:Bytes->nat->Result A)b i acc want:=
 if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then ObjectMore(S i)acc want else
 if c=?93 then ObjectDone(if want&&negb(length acc=?0)then 0 else S i)else
 if c=?44 then if want then ObjectDone 0 else ObjectMore(S i)acc true else
 if c=?123 then if negb want then ObjectDone 0 else
 match reader b i with
 |Failure _ _=>ObjectDone 0
 |Success value endpoint=>if i<?endpoint then ObjectMore endpoint(value::acc)false else ObjectDone 0 end
 else ObjectDone 0 else ObjectDone 0.
Fixpoint objectSourceFuel A(reader:Bytes->nat->Result A)fuel b i acc want:=match fuel with
 |0=>None
 |S fuel=>match objectSourceNext A reader b i acc want with
  |ObjectDone endpoint=>Some endpoint
  |ObjectMore next values want'=>objectSourceFuel A reader fuel b next values want' end end.
Theorem object_source_readout A reader fuel b i acc want endpoint:
 objectSourceFuel A reader fuel b i acc want=Some endpoint->
 endpoint=readerEnd(ScanCursorList.loopFuel(Nat.eqb 123)reader fuel b i acc want).
Proof.
 revert i acc want;induction fuel as[|fuel IH];intros i acc want Run;[discriminate|].
 cbn[objectSourceFuel]in Run;unfold objectSourceNext in Run;cbn[ScanCursorList.loopFuel].
 rewrite(Nat.eqb_sym 123(ScanCursor.byteAt b i)).
 destruct(i<?length b);[|inversion Run;reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;exact Run|].
 destruct(ScanCursor.byteAt b i=?93);[destruct(want&&negb(length acc=?0));inversion Run;reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[inversion Run;reflexivity|apply IH;exact Run]|].
 destruct(ScanCursor.byteAt b i=?123);[|inversion Run;reflexivity].
 destruct want;cbn[negb]in *;[|inversion Run;reflexivity].
 destruct(reader b i)as[value ending|tag error];[|inversion Run;reflexivity].
 destruct(i<?ending);[apply IH;exact Run|inversion Run;reflexivity].
Qed.
Theorem object_list_enough A start(reader:Bytes->nat->Result A)first second b i acc want:
 length b-i<=first->length b-i<=second->
 ScanCursorList.loopFuel start reader first b i acc want=ScanCursorList.loopFuel start reader second b i acc want.
Proof.
 revert second i acc want;induction first as[|first IH];intros second i acc want First Second.
 - destruct second;[reflexivity|];cbn[ScanCursorList.loopFuel];
   assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
 - destruct second.
   + cbn[ScanCursorList.loopFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
   + cbn[ScanCursorList.loopFuel];destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
     destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;lia|].
     destruct(ScanCursor.byteAt b i=?93);[reflexivity|].
     destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply IH;lia]|].
     destruct(start(ScanCursor.byteAt b i));[|reflexivity].
     destruct want;cbn[negb];[|reflexivity].
     destruct(reader b i)as[value endpoint|tag error];[|reflexivity].
     destruct(i<?endpoint)eqn:Progress;[apply Nat.ltb_lt in Progress;apply IH;lia|reflexivity].
Qed.
End AguaLFrontSourceObjectListModel.
Print Assumptions AguaLFrontSourceObjectListModel.object_source_readout.
Print Assumptions AguaLFrontSourceObjectListModel.object_list_enough.
