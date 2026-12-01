(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Reinsertion into a not-yet-installed grown region extends its logical sparse
    map, preserving every prior collision path and physical uniqueness. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoMoveMemory AguaLArenaMemoMoveObservations AguaLArenaMemoGrowBounds AguaLArenaMemoRange
  AguaLArenaMemoRehashModel AguaLArenaMemoSlotMissing AguaLArenaMemoSlotFree
  AguaLHoistMemoRelation AguaLFrontTableOverwrite.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoMoveMemory AguaLArenaMemoMoveObservations AguaLArenaMemoGrowBounds AguaLArenaMemoRange
  AguaLArenaMemoRehashModel AguaLArenaMemoSlotMissing AguaLArenaMemoSlotFree
  AguaLHoistMemoRelation AguaLFrontTableOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSparseReinsert.
Local Opaque U W add mul eqb.
Theorem hoist_sparse_reinsert schema m epoch base count sparse key slot steps value :
  MemoRange (memoArray schema) m base count -> MemoAt word word schema hoistWordCodec HoistWordValue epoch base count m sparse -> key<>tombstone -> U value<wordModulus ->
  memoSlotProbe (memoArray schema) m key (W 0) epoch base count=[W 0;slot;steps] ->
  MemoAt word word schema hoistWordCodec HoistWordValue epoch base count (memoMoveMemory (memoArray schema) m slot epoch key (W 0) value)
    (bindFront sparse key value).
Proof.
  intros Range Relation Allowed Fits Miss.
  pose proof (memo_slot_missing word word schema hoistWordCodec HoistWordValue epoch base count m sparse key (W 0) slot steps
    Relation (conj Allowed eq_refl) Miss) as Missing;change (sparse key=None) in Missing.
  destruct Relation as [At [Unique Reach]].
  destruct (memo_slot_free schema m epoch base count key (W 0) slot steps Range Miss)
    as [Inside [Free [distance [Slot Path]]]].
  pose proof (memo_range_small (memoArray schema) m base count slot Range Inside) as Small.
  pose proof (memo_range_record (memoArray schema) m base count slot Range Inside) as Bounds.
  set (final:=memoMoveMemory (memoArray schema) m slot epoch key (W 0) value).
  destruct (memo_move_here schema m slot epoch key (W 0) value Bounds)
    as [Here [Key1 [Key2 Value]]];fold final in Here,Key1,Key2,Value.
  assert (Other:forall j,InRegion base count j -> j<>slot ->
    memoSlotStamp schema final j=memoSlotStamp schema m j /\ memoKey1 schema final j=memoKey1 schema m j /\
    memoKey2 schema final j=memoKey2 schema m j /\ memoValue schema final j=memoValue schema m j).
  { intros j InJ Different;apply memo_move_elsewhere;[exact (proj2 Small)|exact (proj2 (memo_range_small (memoArray schema) m base count j Range InJ))|congruence]. }
  assert (PreserveLive:forall j,InRegion base count j ->
    memoSlotStamp schema m j=epoch -> memoSlotStamp schema final j=epoch).
  { intros j InJ Live;destruct (eqb j slot) eqn:Same;[apply eqb_spec in Same;subst j;exact Here|].
    apply eqb_false in Same;rewrite (proj1 (Other j InJ Same));exact Live. }
  assert (OldDifferent:forall j,InRegion base count j ->
    memoSlotStamp schema m j=epoch -> memoKey1 schema m j=key -> False).
  { intros j InJ Live K1;destruct (At j InJ Live ltac:(rewrite K1;exact Allowed)) as [_ [old [Found Read]]].
    change (sparse (memoKey1 schema m j)=Some old) in Found;rewrite K1,Missing in Found;discriminate. }
  unfold MemoAt;split.
  - intros j InJ LiveJ AllowedJ;destruct (eqb j slot) eqn:Same.
    + apply eqb_spec in Same;subst j;rewrite Key1,Key2,Value.
      split;[exact (conj Allowed eq_refl)|exists value;change (bindFront sparse key value key=Some value /\ HoistWordValue final value value)].
      unfold bindFront;rewrite X64Words.eqb_refl;exact (conj eq_refl (conj eq_refl Fits)).
    + apply eqb_false in Same;destruct (Other j InJ Same) as [OldStamp [OldKey1 [OldKey2 OldValue]]].
      rewrite OldStamp in LiveJ;rewrite OldKey1 in AllowedJ;rewrite OldKey1,OldKey2,OldValue.
      destruct (At j InJ LiveJ AllowedJ) as [Valid [old [Found Read]]];split;[exact Valid|exists old].
      change (bindFront sparse key value (memoKey1 schema m j)=Some old /\ HoistWordValue final (memoValue schema m j) old).
      unfold bindFront;rewrite (proj2 (eqb_false _ _) (OldDifferent j InJ LiveJ));exact (conj Found Read).
  - split.
    + intros j j' InJ InJ' LiveJ LiveJ' AllowedJ Same1 Same2.
      destruct (eqb j slot) eqn:J;destruct (eqb j' slot) eqn:J'.
      * apply eqb_spec in J,J';congruence.
      * apply eqb_spec in J;subst j;apply eqb_false in J';destruct (Other j' InJ' J') as [OldStamp [OldKey1 Rest]].
        rewrite OldStamp in LiveJ';rewrite Key1,OldKey1 in Same1;exfalso;exact (OldDifferent j' InJ' LiveJ' (eq_sym Same1)).
      * apply eqb_spec in J';subst j';apply eqb_false in J;destruct (Other j InJ J) as [OldStamp [OldKey1 Rest]].
        rewrite OldStamp in LiveJ;rewrite Key1,OldKey1 in Same1;exfalso;exact (OldDifferent j InJ LiveJ Same1).
      * apply eqb_false in J,J';destruct (Other j InJ J) as [OldStamp [OldKey1 [OldKey2 Rest]]].
        destruct (Other j' InJ' J') as [OldStamp' [OldKey1' [OldKey2' Rest']]].
        rewrite OldStamp in LiveJ;rewrite OldStamp' in LiveJ';rewrite OldKey1 in AllowedJ.
        rewrite OldKey1,OldKey1' in Same1;rewrite OldKey2,OldKey2' in Same2.
        exact (Unique j j' InJ InJ' LiveJ LiveJ' AllowedJ Same1 Same2).
    + intros x v Updated;change (x=x /\ x<>tombstone /\ exists d,
        memoSlotStamp schema final (memoRun base count x (W 0) d)=epoch /\
        memoKey1 schema final (memoRun base count x (W 0) d)=x /\
        memoKey2 schema final (memoRun base count x (W 0) d)=W 0 /\
        forall e,(e<d)%nat -> memoSlotStamp schema final (memoRun base count x (W 0) e)=epoch).
      split;[reflexivity|];unfold bindFront in Updated;destruct (eqb x key) eqn:Same.
      * apply eqb_spec in Same;subst x;split;[exact Allowed|exists distance].
        rewrite <-Slot;split;[exact Here|split;[exact Key1|split;[exact Key2|]]].
        intros earlier Before;apply PreserveLive;[apply (memo_range_run (memoArray schema) m);exact Range|exact (Path earlier Before)].
      * destruct (Reach x v Updated) as [_ [NotTomb [d [Live [K1 [K2 Earlier]]]]]].
        change (x<>tombstone) in NotTomb;split;[exact NotTomb|exists d].
        change (memoSlotStamp schema m (memoRun base count x (W 0) d)=epoch) in Live.
        assert (InD:=memo_range_run (memoArray schema) m base count x (W 0) d Range).
        assert (Different:memoRun base count x (W 0) d<>slot) by (intro Equal;rewrite Equal in Live;contradiction).
        destruct (Other _ InD Different) as [OldStamp [OldKey1 [OldKey2 Rest]]].
        rewrite OldStamp,OldKey1,OldKey2;split;[exact Live|split;[exact K1|split;[exact K2|]]].
        intros e Before;apply PreserveLive;[apply (memo_range_run (memoArray schema) m);exact Range|exact (Earlier e Before)].
Qed.
Print Assumptions hoist_sparse_reinsert.
End AguaLHoistSparseReinsert.
