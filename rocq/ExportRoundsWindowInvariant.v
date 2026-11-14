(** Exact source window invariant: round-zero tables, good late arrays, starts
    and the actual first-key guards retained by the assembly. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ScanTypes ExportRoundsCounters ExportRoundsKeys ExportRoundsChunkTable ExportRoundsSegment
 ExportRoundsBuilder ExportRoundsZero ExportRoundsWindow ExportRoundsLate ExportRoundsChunkOffsets ExportRoundsStarts
 ExportRoundsTagged ExportRoundsAssembly.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsWindowInvariant.
Definition TabAt A(s:ExportRoundsSegment.Seg A)c(t:ExportRoundsBuilder.TB A)(Q:list A->list nat->Prop):=
 (exists T,nth_error(ExportRoundsSegment.tabs s)c=Some T/\
  ExportRoundsChunkTable.initial T=ExportRoundsBuilder.data t/\
  ExportRoundsChunkTable.late T=ExportRoundsBuilder.late t/\
  ExportRoundsChunkTable.slots T=ExportRoundsBuilder.slots t/\Q(ExportRoundsChunkTable.values T)(ExportRoundsChunkTable.done T))/\
 nth_error(ExportRoundsSegment.keys s)c=Some(ExportRoundsBuilder.keys A t).
Definition ChunkInv defaults width P bs W c b:=
 let r:=ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)in
 let G:=ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs in
 ExportRoundsZero.bad r=false/\
 TabAt Name(ExportRoundsWindow.names W)c(ExportRoundsZero.names r)(ExportRoundsLate.LateOK Name G ExportRoundsTagged.NameValue(ExportRoundsZero.names r))/\
 TabAt Level(ExportRoundsWindow.levels W)c(ExportRoundsZero.levels r)(ExportRoundsLate.LateOK Level G ExportRoundsTagged.LevelValue(ExportRoundsZero.levels r))/\
 TabAt Expr(ExportRoundsWindow.expressions W)c(ExportRoundsZero.expressions r)(ExportRoundsLate.LateOK Expr G ExportRoundsTagged.ExprValue(ExportRoundsZero.expressions r))/\
 ExportRoundsAssembly.firstOK Name(ExportRoundsWindow.names W)c=true/\
 ExportRoundsAssembly.firstOK Level(ExportRoundsWindow.levels W)c=true/\
 ExportRoundsAssembly.firstOK Expr(ExportRoundsWindow.expressions W)c=true.
Record WinInv defaults width P bs W:Prop:=mkWinInv{
 count:ExportRoundsWindow.chunks W=length bs;
 name_tables:length(ExportRoundsSegment.tabs(ExportRoundsWindow.names W))=ExportRoundsWindow.chunks W;
 level_tables:length(ExportRoundsSegment.tabs(ExportRoundsWindow.levels W))=ExportRoundsWindow.chunks W;
 expr_tables:length(ExportRoundsSegment.tabs(ExportRoundsWindow.expressions W))=ExportRoundsWindow.chunks W;
 name_keys:length(ExportRoundsSegment.keys(ExportRoundsWindow.names W))=ExportRoundsWindow.chunks W;
 level_keys:length(ExportRoundsSegment.keys(ExportRoundsWindow.levels W))=ExportRoundsWindow.chunks W;
 expr_keys:length(ExportRoundsSegment.keys(ExportRoundsWindow.expressions W))=ExportRoundsWindow.chunks W;
 chunk:forall c b,nth_error bs c=Some b->ChunkInv defaults width P bs W c b;
 name_starts:ExportRoundsSegment.starts(ExportRoundsWindow.names W)=ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsWindow.names W))0(ExportRoundsCounters.names(ExportRoundsWindow.c0 W))[ExportRoundsCounters.names(ExportRoundsWindow.c0 W)];
 level_starts:ExportRoundsSegment.starts(ExportRoundsWindow.levels W)=ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsWindow.levels W))0(ExportRoundsCounters.levels(ExportRoundsWindow.c0 W))[ExportRoundsCounters.levels(ExportRoundsWindow.c0 W)];
 expr_starts:ExportRoundsSegment.starts(ExportRoundsWindow.expressions W)=ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsWindow.expressions W))0(ExportRoundsCounters.expressions(ExportRoundsWindow.c0 W))[ExportRoundsCounters.expressions(ExportRoundsWindow.c0 W)]}.
Definition discard r:=ExportRoundsZero.mkR0(ExportRoundsZero.names r)(ExportRoundsZero.levels r)(ExportRoundsZero.expressions r)[](ExportRoundsZero.progress r)(ExportRoundsZero.bad r).
Theorem assembled_table A default a os(f:ExportRoundsZero.R0->ExportRoundsBuilder.TB A)c o G inj:
 nth_error os c=Some o->TabAt A(ExportRoundsAssembly.segment A a(map(fun o=>ExportRoundsBuilder.tab A default(f o))os)(map(fun o=>ExportRoundsBuilder.keys A(f o))os))c(f o)(ExportRoundsLate.LateOK A G inj(f o)).
Proof.
 intro Found;split.
 - exists(ExportRoundsBuilder.tab A default(f o));split.
   + cbn[ExportRoundsAssembly.segment ExportRoundsSegment.tabs];rewrite nth_error_map,Found;reflexivity.
   + split;[reflexivity|split;[reflexivity|split;[reflexivity|apply ExportRoundsLate.initial]]].
 - cbn[ExportRoundsAssembly.segment ExportRoundsSegment.keys];rewrite nth_error_map,Found;reflexivity.
Qed.
Theorem ofRound0 defaults width P c0 bs os:length os=length bs->
 (forall c b,nth_error bs c=Some b->nth_error os c=Some(discard(ExportRoundsZero.round0 defaults P c0 c(ExportRoundsChunkOffsets.recsOf width b))))->
 ExportRoundsAssembly.after0(ExportRoundsAssembly.ofRound0 defaults c0 os)os=true->
 WinInv defaults width P bs(ExportRoundsAssembly.ofRound0 defaults c0 os).
Proof.
 intros Length Outputs Checked;constructor.
 - exact Length.
 - apply length_map.
 - apply length_map.
 - apply length_map.
 - apply length_map.
 - apply length_map.
 - apply length_map.
 - intros c b Found;specialize(Outputs c b Found).
   pose proof(ExportRoundsAssembly.after0_chunk _ _ _ _ Checked Outputs)as[Bad[N[L E]]].
   unfold ChunkInv;cbn[ExportRoundsAssembly.ofRound0 ExportRoundsWindow.c0];split;[exact Bad|].
   split;[eapply assembled_table with(o:=discard(ExportRoundsZero.round0 defaults P c0 c(ExportRoundsChunkOffsets.recsOf width b)));exact Outputs|split;[eapply assembled_table with(o:=discard(ExportRoundsZero.round0 defaults P c0 c(ExportRoundsChunkOffsets.recsOf width b)));exact Outputs|split;[eapply assembled_table with(o:=discard(ExportRoundsZero.round0 defaults P c0 c(ExportRoundsChunkOffsets.recsOf width b)));exact Outputs|auto]]].
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
End ExportRoundsWindowInvariant.
Print Assumptions ExportRoundsWindowInvariant.ofRound0.
