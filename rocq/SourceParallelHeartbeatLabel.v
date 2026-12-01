(** The literal ParInstall.commitLoop label includes the source record
    index for present declarations; absent declarations use record j. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax SourceDriverText ScanTypes ScanDecimalRender.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelHeartbeatLabel.
Definition label ds key:=match nth_error ds key with
 |Some d=>SourceDriverText.label d++ScanTypes.bytes(" (#"%string)++ScanDecimalRender.digits key++[41]
 |None=>ScanTypes.bytes("record "%string)++ScanDecimalRender.digits key end.
Theorem present ds key d:nth_error ds key=Some d->
 label ds key=SourceDriverText.label d++ScanTypes.bytes(" (#"%string)++ScanDecimalRender.digits key++[41].
Proof. intro At;unfold label;rewrite At;reflexivity. Qed.
Theorem absent ds key:nth_error ds key=None->label ds key=ScanTypes.bytes("record "%string)++ScanDecimalRender.digits key.
Proof. intro At;unfold label;rewrite At;reflexivity. Qed.
End SourceParallelHeartbeatLabel.
