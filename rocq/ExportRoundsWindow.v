(** The actual source window and borrowed chunk geometry. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportRoundsCounters ExportRoundsKeys ExportRoundsChunkTable ExportRoundsSegment.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsWindow.
Record Win:=mkWin{c0:ExportRoundsCounters.Ctr;names:ExportRoundsSegment.Seg Name;
 levels:ExportRoundsSegment.Seg Level;expressions:ExportRoundsSegment.Seg Expr;chunks:nat}.
Record Geo:=mkGeo{chunk:nat;ln:nat;ll:nat;le:nat;kn:ExportRoundsKeys.Keys;kl:ExportRoundsKeys.Keys;ke:ExportRoundsKeys.Keys;
 dn:list Name;dl:list Level;de:list Expr;latn:list nat;latl:list nat;late:list nat;lsn:list nat;lsl:list nat;lse:list nat}.
Definition start W c:=ExportRoundsCounters.mkCtr(nth c(ExportRoundsSegment.starts(names W))0)
 (nth c(ExportRoundsSegment.starts(levels W))0)(nth c(ExportRoundsSegment.starts(expressions W))0).
Definition cEnd W:=start W(chunks W).
Definition geo W c:=
 let tn:=nth c(ExportRoundsSegment.tabs(names W))(ExportRoundsChunkTable.blank Name)in
 let tl:=nth c(ExportRoundsSegment.tabs(levels W))(ExportRoundsChunkTable.blank Level)in
 let te:=nth c(ExportRoundsSegment.tabs(expressions W))(ExportRoundsChunkTable.blank Expr)in
 mkGeo c(nth c(ExportRoundsSegment.starts(names W))0)(nth c(ExportRoundsSegment.starts(levels W))0)
 (nth c(ExportRoundsSegment.starts(expressions W))0)
 (nth c(ExportRoundsSegment.keys(names W))ExportRoundsKeys.default)
 (nth c(ExportRoundsSegment.keys(levels W))ExportRoundsKeys.default)
 (nth c(ExportRoundsSegment.keys(expressions W))ExportRoundsKeys.default)
 (ExportRoundsChunkTable.initial tn)(ExportRoundsChunkTable.initial tl)(ExportRoundsChunkTable.initial te)
 (ExportRoundsChunkTable.late tn)(ExportRoundsChunkTable.late tl)(ExportRoundsChunkTable.late te)
 (ExportRoundsChunkTable.slots tn)(ExportRoundsChunkTable.slots tl)(ExportRoundsChunkTable.slots te).
End ExportRoundsWindow.
