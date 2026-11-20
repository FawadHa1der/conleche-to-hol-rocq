(** Dense/sparse source-ID lookup is invariant under its existing physical
    table frame. In particular, appending pool cells cannot change a lookup. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDense AguaLFrontIdLookup AguaLFrontTableFrame
 AguaLArenaMemoFindFunction AguaLArenaMemoLayout AguaLArenaProtectedMemos.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDense AguaLFrontIdLookup AguaLFrontTableFrame
 AguaLArenaMemoFindFunction AguaLArenaMemoLayout AguaLArenaProtectedMemos.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdLookupFrame.
Theorem front_id_lookup_frame array counter schema m after i:
 FrontTableFrame array counter schema m after->frontIdLookup array counter schema after i=frontIdLookup array counter schema m i.
Proof.
 intros[Dense Counter Memo];unfold frontIdLookup;rewrite Counter.
 assert(Read:frontDenseRead after array i=frontDenseRead m array i)by(unfold frontDenseRead,readWord;rewrite Dense;reflexivity).
 rewrite Read;destruct(U i<?U(readWord m(tier0 1)counter));[reflexivity|].
 destruct(memo_frame_header schema m after Memo)as[Stamp[Base[Count Slots]]].
 assert(Probe:memoFindModel schema after i(W 0)=memoFindModel schema m i(W 0)).
 { unfold memoFindModel;rewrite Stamp,Base,Count,(proj1 Memo);reflexivity. }
 rewrite Probe;destruct(memoFindModel schema m i(W 0))as[|flag[|slot[|steps[|other rest]]]];try reflexivity.
 destruct(eqb flag(W 1));[|reflexivity].
 unfold memoValue,readWord;rewrite(proj1 Memo);reflexivity.
Qed.
End AguaLFrontIdLookupFrame.
Print Assumptions AguaLFrontIdLookupFrame.front_id_lookup_frame.
