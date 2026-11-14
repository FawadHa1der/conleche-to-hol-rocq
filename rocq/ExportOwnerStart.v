(** Actual owner round-zero replies, with pending records retained locally. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ExportStreamScan ExportRoundsZero ExportRoundsWindowInvariant ExportRoundsChunkOffsets ExportOwnerReply ExportOwnerState.
Import ListNotations ExportOwnerReply ExportOwnerState.
Unset Implicit Arguments.
Module ExportOwnerStart.
Definition absent A Q(filler:A)(c:nat):ORes A Q.
Proof. refine(mkORes A Q c[]false filler _);intro Impossible;discriminate. Defined.
Definition Payload:Type:=(ExportRoundsZero.R0*(nat*nat))%type.
Definition R0Q defaults width P c0 c b(x:Payload):=
 fst x=ExportRoundsWindowInvariant.discard(ExportRoundsZero.round0 defaults P c0 c(ExportRoundsChunkOffsets.recsOf width b))/\
 snd(snd x)=length(ExportRoundsChunkOffsets.recsOf width b).
Definition defaultPayload:Payload:=(ExportRoundsZero.finish ExportRoundsZero.initial true,(0,0)).
Definition reply defaults width P c0(c:nat)(m:Mine width):ORes Payload(R0Q defaults width P c0).
Proof.
 set(o:=ExportRoundsZero.round0 defaults P c0 c(ExportStreamScan.records(mineScan m))).
 refine(mkORes Payload(R0Q defaults width P c0)c(mineBytes m)true
 (ExportRoundsWindowInvariant.discard o,(length(ExportRoundsZero.pend o),length(ExportStreamScan.records(mineScan m))))_).
 intro OK;unfold R0Q,ExportRoundsChunkOffsets.recsOf;rewrite<-(mineScanOK width m);split;reflexivity.
Defined.
Definition fromNext defaults width P c0 c(m:option(Mine width)):=match m with
 |Some x=>reply defaults width P c0 c x|None=>absent Payload(R0Q defaults width P c0)defaultPayload c end.
End ExportOwnerStart.
Print Assumptions ExportOwnerStart.fromNext.
