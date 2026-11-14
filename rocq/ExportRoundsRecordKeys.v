(** The source idsT: indices bound by a chunk's records, in source order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ExportRoundsZeroLookup.
Import ListNotations ScanTypes ExportRoundsZeroLookup.
Unset Implicit Arguments.
Module ExportRoundsRecordKeys.
Definition idAt table record:=match table,record with
 |NameTable,LRName id _|LevelTable,LRLevel id _|ExprTable,LRExpr id _=>Some id|_,_=>None end.
Fixpoint idsT table records:=match records with
 |[]=>[]|r::rs=>match idAt table r with Some id=>id::idsT table rs|None=>idsT table rs end end.
Theorem append table left right:idsT table(left++right)=idsT table left++idsT table right.
Proof. induction left as[|r rs IH];[reflexivity|];cbn[idsT app];destruct(idAt table r);cbn[app];rewrite IH;reflexivity. Qed.
Theorem singleton table record:idsT table[record]=match idAt table record with Some id=>[id]|None=>[]end.
Proof. cbn[idsT];destruct(idAt table record);reflexivity. Qed.
End ExportRoundsRecordKeys.
