(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Sparse logical interpretation is unchanged when every region record is
    preserved; its word-handle values have no hidden memory dependency. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLHoistMemoRelation AguaLHoistMemoRehashInvariant.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLHoistMemoRelation AguaLHoistMemoRehashInvariant.
Unset Implicit Arguments.
Module AguaLHoistMemoAtFrame.
Theorem hoist_memo_at_frame schema epoch base count m final table :
  MemoRange (memoArray schema) m base count ->
  (forall j,InRegion base count j -> HoistMemoRecordEqual schema final m j) ->
  MemoAt word word schema hoistWordCodec HoistWordValue epoch base count m table ->
  MemoAt word word schema hoistWordCodec HoistWordValue epoch base count final table.
Proof.
  intros Range Records [At [Unique Reach]];split.
  - intros j Inside Live Allowed;destruct (Records j Inside) as [S [K1 [K2 V]]].
    rewrite S in Live;rewrite K1 in Allowed;rewrite K1,K2,V.
    destruct (At j Inside Live Allowed) as [Valid [value [Found Reading]]];split;[exact Valid|exists value;auto].
  - split.
    + intros j j' Inside Inside' Live Live' Allowed Same1 Same2.
      destruct (Records j Inside) as [S [K1 [K2 V]]];destruct (Records j' Inside') as [S' [K1' [K2' V']]].
      rewrite S in Live;rewrite S' in Live';rewrite K1 in Allowed;rewrite K1,K1' in Same1;rewrite K2,K2' in Same2.
      exact (Unique j j' Inside Inside' Live Live' Allowed Same1 Same2).
    + intros key value Found;destruct (Reach key value Found) as [Decode [Allowed [distance [Live [K1 [K2 Path]]]]]].
      split;[exact Decode|split;[exact Allowed|exists distance]].
      change (memoSlotStamp schema final (memoRun base count key (W 0) distance)=epoch /\
        memoKey1 schema final (memoRun base count key (W 0) distance)=key /\
        memoKey2 schema final (memoRun base count key (W 0) distance)=W 0 /\
        forall earlier,(earlier<distance)%nat -> memoSlotStamp schema final (memoRun base count key (W 0) earlier)=epoch).
      destruct (Records _ (memo_range_run (memoArray schema) m base count key (W 0) distance Range)) as [S [Key1 [Key2 V]]].
      rewrite S,Key1,Key2;split;[exact Live|split;[exact K1|split;[exact K2|]]].
      intros earlier Before;rewrite (proj1 (Records _ (memo_range_run (memoArray schema) m base count key (W 0) earlier Range)));exact (Path earlier Before).
Qed.
Print Assumptions hoist_memo_at_frame.
End AguaLHoistMemoAtFrame.
