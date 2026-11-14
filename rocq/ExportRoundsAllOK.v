(** Source Dense's complete serial fold, with exact declaration order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC ExportFastDriver ExportStreamScan
 ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsHolds ExportRoundsLineOK.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsHolds ExportRoundsLineOK.
Unset Implicit Arguments.
Module ExportRoundsAllOK.
Fixpoint AllOK T c records:Prop:=match records with[]=>True|r::rs=>LineOK T c r/\AllOK T(step c r)rs end.
Fixpoint declsAlong T c records acc:=match records with[]=>acc|r::rs=>
 declsAlong T(step c r)rs(match lineDecl T c r with Some value=>acc++[value]|None=>acc end)end.
Theorem forall_lines T records:forall c,
 (forall p r,nth_error records p=Some r->LineOK T(ctrAt c records p)r)->AllOK T c records.
Proof.
 induction records as[|x xs IH];intros c Lines;[exact I|split].
 - exact(Lines 0 x eq_refl).
 - apply IH;intros p r Found;exact(Lines(S p)r Found).
Qed.
Theorem serial records:forall T c st number,AllOK T c records->Holds st T c->exists next,
 ExportStreamScan.applyList st records number=inr(next,number+length records)/\
 Holds next T(stepAll c records)/\st_decls next=declsAlong T c records(st_decls st).
Proof.
 induction records as[|r rs IH];intros T c st number OK Held.
 - exists st;rewrite Nat.add_0_r;split;[reflexivity|split;[exact Held|reflexivity]].
 - destruct OK as[Head Tail];destruct(serial_line T c r st Head Held)as[mid[Run[HeldMid DeclMid]]].
   destruct(IH T(step c r)mid(S number)Tail HeldMid)as[next[Rest[HeldNext DeclNext]]].
   exists next;split.
   + cbn[ExportStreamScan.applyList];unfold ExportFastDriver.applyRecord;rewrite Run,Rest.
     cbn[length];f_equal;f_equal;lia.
   + split;[exact HeldNext|cbn[declsAlong];rewrite DeclNext,DeclMid;reflexivity].
Qed.
End ExportRoundsAllOK.
Print Assumptions ExportRoundsAllOK.serial.
