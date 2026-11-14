(** Actual completed rounds, owner page slices and successful chunkDecls compose
    to the exact serial record fold and a valid published prior. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ExportStreamScan ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsPages ExportRoundsSelector
 ExportRoundsHolds ExportRoundsAllOK ExportRoundsGoodSerial ExportRoundsWindow ExportRoundsChunkOffsets
 ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowLimits ExportRoundsPublishedLookup
 ExportRoundsWindowPublication ExportRoundsWindowGoodTables ExportRoundsDeclarations ExportRoundsWindowDeclarations.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowSerial.
Theorem held st P W P':ExportRoundsWindowGoodTables.View P W P'->
 ExportRoundsHolds.Holds st(ExportRoundsPages.tabs P)(ExportRoundsWindow.c0 W)->
 ExportRoundsHolds.Holds st(ExportRoundsPages.tabs P')(ExportRoundsWindow.c0 W).
Proof.
 intros View[N L E];constructor;intro j.
 - rewrite N;destruct(j<?ExportRoundsCounters.names(ExportRoundsWindow.c0 W))eqn:Before;[|reflexivity].
   symmetry;change(ExportRoundsPages.get Name(pages Name Names P')j=ExportRoundsPages.get Name(pages Name Names P)j).
   rewrite View;unfold ExportRoundsPublishedLookup.pageView;cbn[table ExportRoundsCounterOrder.atTable];rewrite Before;reflexivity.
 - rewrite L;destruct(j<?ExportRoundsCounters.levels(ExportRoundsWindow.c0 W))eqn:Before;[|reflexivity].
   symmetry;change(ExportRoundsPages.get Level(pages Level Levels P')j=ExportRoundsPages.get Level(pages Level Levels P)j).
   rewrite View;unfold ExportRoundsPublishedLookup.pageView;cbn[table ExportRoundsCounterOrder.atTable];rewrite Before;reflexivity.
 - rewrite E;destruct(j<?ExportRoundsCounters.expressions(ExportRoundsWindow.c0 W))eqn:Before;[|reflexivity].
   symmetry;change(ExportRoundsPages.get Expr(pages Expr Expressions P')j=ExportRoundsPages.get Expr(pages Expr Expressions P)j).
   rewrite View;unfold ExportRoundsPublishedLookup.pageView;cbn[table ExportRoundsCounterOrder.atTable];rewrite Before;reflexivity.
Qed.
Theorem serial defaults width P bs W owners st number:WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->
 ExportRoundsWindowPublication.PriorInv P(ExportRoundsWindow.c0 W)->0<owners->
 (forall c b,nth_error bs c=Some b->exists ds,ExportRoundsDeclarations.chunkDecls P W c(ExportRoundsChunkOffsets.recsOf width b)=Some ds)->
 ExportRoundsHolds.Holds st(ExportRoundsPages.tabs P)(ExportRoundsWindow.c0 W)->
 let P':=ExportRoundsWindowPublication.prior_after defaults P W owners in
 ExportRoundsWindowPublication.PriorInv P'(ExportRoundsWindow.cEnd W)/\exists next,
 ExportStreamScan.applyList st(ExportRoundsChunkOffsets.chunkRecs width bs)number=inr(next,number+length(ExportRoundsChunkOffsets.chunkRecs width bs))/\
 ExportRoundsHolds.Holds next(ExportRoundsPages.tabs P')(ExportRoundsWindow.cEnd W)/\
 st_decls next=ExportRoundsAllOK.declsAlong(ExportRoundsPages.tabs P')(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs)(st_decls st).
Proof.
 intros Inv Full Prior Owners Declarations Held P'.
 assert(View:ExportRoundsWindowGoodTables.View P W P').
 {intros A Sel j;exact(proj2(ExportRoundsWindowPublication.publication defaults width P bs W owners Inv Full Prior Owners A Sel)j). }
 split;[exact(ExportRoundsWindowPublication.invariant defaults width P bs W owners Inv Full Prior Owners)|].
 destruct(ExportRoundsGoodSerial.serial(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsPages.tabs P')st number
  (ExportRoundsWindowGoodTables.published defaults width P bs W owners Inv Full Prior Owners)
  (ExportRoundsWindowDeclarations.all defaults width P bs W P' Inv View Declarations)(held st P W P' View Held))as[next[Run[Next Output]]].
 exists next;split;[exact Run|split;[rewrite(ExportRoundsWindowLimits.cEnd defaults width P bs W Inv);exact Next|exact Output]].
Qed.
End ExportRoundsWindowSerial.
Print Assumptions ExportRoundsWindowSerial.serial.
