(** The emitted list counter and cursor retain exact natural values while
    source payloads remain in the source accumulator. Cursor consumption
    bounds the counter and rules out word wrap in every accepted iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontObjectListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontObjectListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectListState.
Record ObjectListFrame m i amount want s:Prop:={
 object_heap:heap s=m;object_cursor:locals s 0%nat=W(Z.of_nat i);
 object_count:locals s 1%nat=W(Z.of_nat amount);object_want:locals s 2%nat=wantWord want}.
Definition ObjectReaderSource A m value(reader:Bytes->nat->Result A):=
 forall i,(i<=List.length(frontInput m))%nat->
 value m(W(Z.of_nat i))=W(Z.of_nat(readerEnd(reader(frontInput m)i)))/\
 (readerEnd(reader(frontInput m)i)<=List.length(frontInput m))%nat.
Definition ObjectSourcePost A m(step:ObjectSourceStep A)q t:=match step with
 |ObjectDone endpoint=>q=Returned[W(Z.of_nat endpoint)]
 |ObjectMore next acc want=>q=Normal/\ObjectListFrame m next(List.length acc)want t end.
Local Opaque word byte U W add.
Lemma object_frame_byte m i amount want s c:ObjectListFrame m i amount want s->
 ObjectListFrame m i amount want(setLoc s 3 c).
Proof. intros[Heap Cursor Count Want];constructor;assumption. Qed.
Lemma object_frame_increment m i amount want s:ObjectListFrame m i amount want s->
 ObjectListFrame m(Datatypes.S i)amount want(setLoc s 0(add(locals s 0%nat)(W 1))).
Proof.
 intros[Heap Cursor Count Want];constructor;cbn[setLoc heap locals Nat.eqb];try assumption;rewrite Cursor;apply natural_increment.
Qed.
Lemma object_frame_comma m i amount want s:ObjectListFrame m i amount want s->
 ObjectListFrame m(Datatypes.S i)amount true(setLoc(setLoc s 0(add(locals s 0%nat)(W 1)))2(W 1)).
Proof.
 intros[Heap Cursor Count Want];constructor;cbn[setLoc heap locals Nat.eqb wantWord];try assumption;try reflexivity;
 rewrite Cursor;apply natural_increment.
Qed.
Lemma object_frame_child m i amount want s endpoint:ObjectListFrame m i amount want s->
 ObjectListFrame m endpoint(Datatypes.S amount)false(objectListNext(setLoc s 4(W(Z.of_nat endpoint)))).
Proof.
 intros[Heap Cursor Count Want];constructor;cbn[objectListNext setLoc heap locals Nat.eqb wantWord];try assumption;try reflexivity;
 rewrite Count;apply natural_increment.
Qed.
End AguaLFrontSourceObjectListState.
Print Assumptions AguaLFrontSourceObjectListState.object_frame_child.
