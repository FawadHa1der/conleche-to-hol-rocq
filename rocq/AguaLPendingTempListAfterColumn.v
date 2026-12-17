(** The sparse level table has four-word records. Every fourth cell
    is narrow even outside the live region. This representation property
    is independent of probe correctness, freshness and the table epoch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoMoveMemory
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutNoGrow
  AguaLArenaMemoRehashModel AguaLArenaMemoGrowModel AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoMoveMemory AguaLArenaMemoFreshMemory
  AguaLArenaMemoPutNoGrow AguaLArenaMemoRehashModel AguaLArenaMemoGrowModel
  AguaLPendingTempHandles.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterColumn.
Definition schema := MemoSchema 73 (W 66).
Definition Column m := forall slot, Low (readWord m (tier0 73) (memoAddress slot 3)).
Local Opaque U W memoAddress.
Lemma frame m t : words t (tier0 73) = words m (tier0 73) -> Column m -> Column t.
Proof.
  intros Same Start slot. unfold readWord. rewrite Same. apply Start.
Qed.
Lemma value m i v : Column m -> Low v -> Column (set64 m (tier0 73) i v).
Proof.
  intros Start Small slot. rewrite read_word_set64.
  match goal with
  | |- Low (if ?b then _ else _) => destruct b; [exact Small|exact (Start slot)]
  end.
Qed.
Lemma control m i v : Column m -> Column (set64 m (tier0 1) i v).
Proof.
  intros Start slot. rewrite read_word_set64_other by discriminate. apply Start.
Qed.
Lemma header m j v : 0 <= j < 3 -> Column m -> Column (set64 m (tier0 73) (W j) v).
Proof.
  intros Field Start slot. rewrite read_word_set64_index;[apply Start|].
  intro E. exact (memo_value_not_header slot j Field (eq_sym E)).
Qed.
Lemma record m i j v : 0 <= j < 3 -> Column m ->
  Column (set64 m (tier0 73) (memoAddress i j) v).
Proof.
  intros Field Start slot. rewrite read_word_set64_index;[apply Start|].
  intro E. exact (memo_value_not_field slot i j Field (eq_sym E)).
Qed.
Lemma fresh m slot epoch x y live : Column m ->
  Column (memoFreshPrefix schema m slot epoch x y live).
Proof.
  intro Start. unfold memoFreshPrefix,memoFreshHead.
  cbn [schema memoArray]. apply control.
  apply record;[lia|]. apply record;[lia|]. apply record;[lia|exact Start].
Qed.
Lemma move m slot epoch x y cursor : Column m ->
  Column (memoMoveMemory 73 m slot epoch x y (memoRecordWord 73 m cursor 3)).
Proof.
  intro Start. unfold memoMoveMemory. apply value;[|exact (Start cursor)].
  apply record;[lia|]. apply record;[lia|]. apply record;[lia|exact Start].
Qed.
Lemma rehash depth epoch base count cursor live m t out :
  memoRehashFuel depth 73 epoch base count cursor live m = Some (t,out) ->
  Column m -> Column t.
Proof.
  revert cursor live m. induction depth as [|depth IH];intros cursor live m Run Start.
  - injection Run as Same _. subst t. exact Start.
  - cbn [memoRehashFuel] in Run.
    destruct (U cursor <? U base);[|injection Run as Same _;subst t;exact Start].
    destruct (memoRehashLive 73 m epoch cursor);[|exact (IH _ _ _ Run Start)].
    destruct (memoSlotProbe 73 m (memoRecordWord 73 m cursor 1)
      (memoRecordWord 73 m cursor 2) epoch base count) as [|flag rest];[discriminate Run|].
    destruct (X64Words.eqb flag (W 0));[|discriminate Run].
    eapply IH;[exact Run|]. apply move. exact Start.
Qed.
Lemma grow epoch base count m t live :
  memoGrowAt schema epoch base count m = Some (t,live) -> Column m -> Column t.
Proof.
  intros Run Start. unfold memoGrowAt in Run.
  destruct (X64Words.eqb (mul count (W 2)) (W 0));[discriminate Run|].
  destruct (U (evalBin X64CompilerBin.BShr (len64 m (tier0 (memoArray schema))) (W 2)) <?
    U (add (add base count) (mul count (W 2))));[discriminate Run|].
  cbn [schema memoArray] in Run.
  destruct (memoRehash 73 epoch (add base count) (mul count (W 2)) base (W 0) m)
    as [[mid n]|] eqn:Loop;[|discriminate Run].
  injection Run as Same _. subst t. unfold memoGrowMemory. cbn [schema memoArray].
  apply control. apply header;[lia|]. apply header;[lia|]. apply header;[lia|].
  unfold memoRehash in Loop. exact (rehash _ _ _ _ _ _ _ _ _ Loop Start).
Qed.
End AguaLPendingTempListAfterColumn.
Print Assumptions AguaLPendingTempListAfterColumn.frame
  AguaLPendingTempListAfterColumn.value AguaLPendingTempListAfterColumn.fresh
  AguaLPendingTempListAfterColumn.rehash AguaLPendingTempListAfterColumn.grow.
