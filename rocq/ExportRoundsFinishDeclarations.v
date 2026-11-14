(** The actual joined owner declaration arrays are the serial declaration order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsPages ExportRoundsCounters ExportRoundsGood ExportRoundsWindow
 ExportRoundsChunkOffsets ExportRoundsWindowInvariant ExportRoundsWindowGoodTables ExportRoundsWindowDeclarations
 ExportRoundsDeclarations ExportRoundsFinishing ExportRoundsDeclarationPieces ExportRoundsAllOK ExportRoundsJoinParts.
Import ListNotations ExportRoundsWindowInvariant ExportRoundsFinishing.
Unset Implicit Arguments.
Module ExportRoundsFinishDeclarations.
Theorem pieces defaults width P bs W P' ps:WinInv defaults width P bs W->AllFinished defaults width P bs W ps->
 ExportRoundsWindowGoodTables.View P W P'->map ds ps=
 ExportRoundsDeclarationPieces.pieces(ExportRoundsPages.tabs P')(ExportRoundsWindow.c0 W)(map(ExportRoundsChunkOffsets.recsOf width)bs).
Proof.
 intros Inv Finished View;pose proof(proj1 Finished)as Size;apply nth_error_ext;intro c;rewrite nth_error_map.
 destruct(nth_error ps c)as[x|]eqn:At.
 - assert(Inside:c<length bs)by(rewrite<-Size;apply nth_error_Some;rewrite At;discriminate).
   assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
   pose proof(proj2 Finished c(nth c bs[])x Found At)as[_[_[_[_[_ Run]]]]].
   pose proof(proj1(ExportRoundsWindowDeclarations.chunk defaults width P bs W P' c(nth c bs[])(ds x)Inv Found View Run))as Output.
   rewrite ExportRoundsDeclarationPieces.counter in Output.
   rewrite(ExportRoundsDeclarationPieces.at_piece _ _ _ c(ExportRoundsChunkOffsets.recsOf width(nth c bs[]))ltac:(rewrite nth_error_map,Found;reflexivity)).
   cbn[option_map];rewrite Output;reflexivity.
 - apply nth_error_None in At;cbn[option_map];symmetry;apply nth_error_None.
   rewrite ExportRoundsDeclarationPieces.size,length_map;lia.
Qed.
Theorem joined defaults width P bs W P' ps acc:WinInv defaults width P bs W->AllFinished defaults width P bs W ps->
 ExportRoundsWindowGoodTables.View P W P'->
 ExportRoundsAllOK.declsAlong(ExportRoundsPages.tabs P')(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs)acc=acc++joinD ps.
Proof.
 intros Inv Finished View;unfold ExportRoundsChunkOffsets.chunkRecs,joinD;rewrite ExportRoundsDeclarationPieces.joined,ExportRoundsJoinParts.contents.
 rewrite(pieces defaults width P bs W P' ps Inv Finished View);reflexivity.
Qed.
End ExportRoundsFinishDeclarations.
Print Assumptions ExportRoundsFinishDeclarations.joined.
