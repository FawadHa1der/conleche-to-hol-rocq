(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Old-record recovery and the skipped-record transition of the constructive
    sparse rehash invariant. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoGeometry AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoRehashModel AguaLArenaMemoGrowBounds AguaLArenaMemoAtPointwise
  AguaLHoistMemoRelation AguaLFrontMemoPrefix AguaLHoistMemoPrefixSteps AguaLHoistMemoRehashInvariant.
Import X64Words AguaL AguaLArenaMemoGeometry AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoRehashModel AguaLArenaMemoGrowBounds AguaLArenaMemoAtPointwise
  AguaLHoistMemoRelation AguaLFrontMemoPrefix AguaLHoistMemoPrefixSteps AguaLHoistMemoRehashInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoRehashFacts.
Local Opaque U W add mul eqb.
Lemma hoist_memo_rehash_live_spec schema m epoch cursor : memoRehashLive (memoArray schema) m epoch cursor=true <->
  memoSlotStamp schema m cursor=epoch /\ memoKey1 schema m cursor<>tombstone.
Proof.
  unfold memoRehashLive,memoRecordWord,memoAddress;rewrite add_zero.
  rewrite Bool.andb_true_iff,Bool.negb_true_iff,eqb_spec,eqb_false;reflexivity.
Qed.
Lemma hoist_memo_rehash_dead_spec schema m epoch cursor : memoRehashLive (memoArray schema) m epoch cursor=false ->
  memoSlotStamp schema m cursor<>epoch \/ memoKey1 schema m cursor=tombstone.
Proof.
  unfold memoRehashLive,memoRecordWord,memoAddress;rewrite add_zero.
  rewrite Bool.andb_false_iff,Bool.negb_false_iff,eqb_false,eqb_spec;tauto.
Qed.
Lemma hoist_memo_rehash_old_record schema old table epoch base newbase newcount cursor m :
  MemoRange (memoArray schema) old newbase newcount -> U cursor<U newbase ->
  HoistMemoRehashInvariant schema old table epoch base newbase newcount cursor m ->
  HoistMemoRecordEqual schema m old cursor.
Proof.
  intros [_ [Positive End]] Before [_ [Outside _]];apply Outside;[unfold memoSlots;lia|left;exact Before].
Qed.
Theorem hoist_memo_rehash_skip schema old table epoch base newbase newcount cursor m :
  MemoRange (memoArray schema) old newbase newcount -> U cursor<U newbase ->
  HoistMemoRehashInvariant schema old table epoch base newbase newcount cursor m ->
  memoRehashLive (memoArray schema) m epoch cursor=false ->
  HoistMemoRehashInvariant schema old table epoch base newbase newcount (add cursor (W 1)) m.
Proof.
  intros Range Before Inv Dead;pose proof (hoist_memo_rehash_old_record schema old table epoch base newbase newcount cursor m Range Before Inv) as [Stamp [Key1 Rest]].
  apply hoist_memo_rehash_dead_spec in Dead;rewrite Stamp,Key1 in Dead.
  destruct Inv as [Frame [Outside [Stamps At]]];split;[exact Frame|split;[exact Outside|split;[exact Stamps|]]].
  eapply memo_at_pointwise;[intro key;symmetry;apply hoist_memo_prefix_dead;[pose proof (U_range newbase);lia|exact Dead]|exact At].
Qed.
Print Assumptions hoist_memo_rehash_skip.
End AguaLHoistMemoRehashFacts.
