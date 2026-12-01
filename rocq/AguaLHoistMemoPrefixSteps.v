(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Exact pointwise prefix-map transitions at a skipped or relocated record,
    and initial/final prefix maps, proved without function extensionality. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLHoistMemoRelation AguaLFrontTableOverwrite AguaLFrontMemoPrefix.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLHoistMemoRelation AguaLFrontTableOverwrite AguaLFrontMemoPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoPrefixSteps.
Local Opaque U W add eqb.
Theorem hoist_memo_prefix_empty schema m table epoch base key : memoPrefixMap schema m table epoch base base key=None.
Proof.
  unfold memoPrefixMap;destruct (memoSeen schema m epoch base base key) eqn:Seen;[|reflexivity].
  apply memo_seen_spec in Seen;destruct Seen as [slot [Lower [Upper _]]];lia.
Qed.
Theorem hoist_memo_prefix_dead schema m table epoch base cursor : U cursor+1<wordModulus ->
  (memoSlotStamp schema m cursor<>epoch \/ memoKey1 schema m cursor=tombstone) ->
  forall key,memoPrefixMap schema m table epoch base (add cursor (W 1)) key=
    memoPrefixMap schema m table epoch base cursor key.
Proof.
  intros Bound Dead key;unfold memoPrefixMap;rewrite memo_seen_step by exact Bound.
  assert (Absent:memoSeenSlot schema m epoch base key cursor=false).
  { destruct (memoSeenSlot schema m epoch base key cursor) eqn:Seen;[|reflexivity].
    apply memo_seen_slot in Seen;destruct Seen as [_ [Live [Allowed _]]];destruct Dead;congruence. }
  rewrite Absent,Bool.orb_false_r;reflexivity.
Qed.
Theorem hoist_memo_prefix_live schema m table epoch base cursor value :
  U cursor+1<wordModulus -> U base<=U cursor -> memoSlotStamp schema m cursor=epoch ->
  memoKey1 schema m cursor<>tombstone -> table (memoKey1 schema m cursor)=Some value ->
  forall key,memoPrefixMap schema m table epoch base (add cursor (W 1)) key=
    bindFront (memoPrefixMap schema m table epoch base cursor) (memoKey1 schema m cursor) value key.
Proof.
  intros Bound Lower Live Allowed Found key;unfold memoPrefixMap,bindFront;rewrite memo_seen_step by exact Bound.
  unfold memoSeenSlot;rewrite (proj2 (Z.leb_le _ _) Lower),Live,X64Words.eqb_refl,(proj2 (eqb_false _ _) Allowed).
  cbn [negb andb];destruct (eqb key (memoKey1 schema m cursor)) eqn:Key.
  - apply eqb_spec in Key;subst key;rewrite Bool.orb_true_r;exact Found.
  - rewrite Bool.orb_false_r;reflexivity.
Qed.
Theorem hoist_memo_prefix_full schema m table epoch base count limit :
  MemoRange (memoArray schema) m base count -> U limit=U base+U count ->
  MemoAt word word schema hoistWordCodec HoistWordValue epoch base count m table ->
  forall key,memoPrefixMap schema m table epoch base limit key=table key.
Proof.
  intros Range Limit [_ [_ Reach]] key;unfold memoPrefixMap.
  destruct (table key) as [value|] eqn:Found;[|destruct memoSeen;reflexivity].
  destruct (Reach key value Found) as [_ [Allowed [distance [Live [Key1 [Key2 Prefix]]]]]].
  change (key<>tombstone) in Allowed.
  change (memoSlotStamp schema m (memoRun base count key (W 0) distance)=epoch) in Live.
  change (memoKey1 schema m (memoRun base count key (W 0) distance)=key) in Key1.
  assert (Seen:memoSeen schema m epoch base limit key=true).
  { apply memo_seen_spec;exists (memoRun base count key (W 0) distance).
    destruct (memo_range_run (memoArray schema) m base count key (W 0) distance Range) as [Lower Upper].
    split;[exact Lower|split;[lia|split;[exact Live|rewrite Key1;auto]]]. }
  rewrite Seen;reflexivity.
Qed.
Print Assumptions hoist_memo_prefix_live.
Print Assumptions hoist_memo_prefix_full.
End AguaLHoistMemoPrefixSteps.
