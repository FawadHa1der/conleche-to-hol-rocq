(** The actual owner finish branch builds all page slices and validates its
    stored scan, completed late slots and actual declaration-builder result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax ExportStreamScan ExportRoundsZero ExportRoundsPages ExportRoundsWindow
 ExportRoundsPageSlices ExportRoundsAssembly ExportRoundsChunkOffsets ExportRoundsDeclarations ExportRoundsByteWindow
 ExportRoundsFinishing ExportOwnerReply ExportOwnerState ExportOwnerStart.
Import ListNotations ExportOwnerReply ExportOwnerState ExportRoundsFinishing.
Unset Implicit Arguments.
Module ExportOwnerFinish.
Definition defaultPart:=mkFinPart[][][][].
Definition isSome A(x:option A):=match x with Some _=>true|None=>false end.
Definition getDecls(x:option(list Declaration)):=match x with Some ds=>ds|None=>[]end.
Definition buildPart defaults P W owners c decls:=mkFinPart
 (ExportRoundsPageSlices.finSlice Name(ExportRoundsZero.defaultName defaults)(ExportRoundsPages.names P)(ExportRoundsWindow.names W)owners c)
 (ExportRoundsPageSlices.finSlice Level(ExportRoundsZero.defaultLevel defaults)(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)owners c)
 (ExportRoundsPageSlices.finSlice Expr(ExportRoundsZero.defaultExpr defaults)(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions W)owners c)decls.
Definition computed defaults width P W owners(c:nat)(x:Cur defaults width):ORes FinPart(FinOK defaults width P W owners).
Proof.
 set(d:=ExportRoundsDeclarations.chunkDecls P W c(ExportStreamScan.records(curScan x))).
 refine(mkORes FinPart(FinOK defaults width P W owners)c(curBytes x)
 (ExportRoundsByteWindow.scanEnds(curBytes x)(curScan x)&&ExportRoundsAssembly.fullAt W c&&isSome _ d)
 (buildPart defaults P W owners c(getDecls d))_).
 intro Checked;apply Bool.andb_true_iff in Checked as[Both SomeD];apply Bool.andb_true_iff in Both as[End Full].
 unfold FinOK;cbn[buildPart pn pl pe ds];split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
 - rewrite<-(curScanOK defaults width x);exact End.
 - split;[exact Full|].
   unfold ExportRoundsChunkOffsets.recsOf;rewrite<-(curScanOK defaults width x);fold d.
   destruct d as[decls|];[reflexivity|discriminate].
Defined.
Definition reply defaults width P W owners c(cur:option(Cur defaults width)):=match cur with
 |None=>ExportOwnerStart.absent FinPart(FinOK defaults width P W owners)defaultPart c
 |Some x=>if isCurrent defaults width x P(ExportRoundsWindow.c0 W)&&(curChunk x=?c)
   then computed defaults width P W owners c x
   else ExportOwnerStart.absent FinPart(FinOK defaults width P W owners)defaultPart c end.
End ExportOwnerFinish.
Print Assumptions ExportOwnerFinish.reply.
