(** Induction on the exact rehash budget. Inactive records are skipped.
    A successful free-slot probe relocates a live record. Duplicate or
    full probes cannot finish the specified operation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoRehashModel
  AguaLArenaMemoMoveMemory AguaLArenaMemoGrowBounds
  AguaLPendingLevelMemo AguaLPendingLqSlots AguaLPendingLqMove.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbe
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoRehashModel
  AguaLArenaMemoMoveMemory AguaLArenaMemoGrowBounds
  AguaLPendingLevelMemo AguaLPendingLqSlots AguaLPendingLqMove.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqRehash.

Local Opaque U W add mul eqb.
Lemma loop old names levels z base count :
  Valid old names levels z ->
  U base = U (memoBase schema old) + U (memoCount schema old) ->
  MemoRange (memoArray schema) old base count ->
  forall fuel cursor live m final moved, Z.to_nat (U base - U cursor) = fuel ->
    U (memoBase schema old) <= U cursor -> U cursor <= U base ->
    Moving old names levels z base count m ->
    memoRehash (memoArray schema) (memoStamp schema old) base count cursor live m =
      Some (final,moved) ->
    Moving old names levels z base count final.
Proof.
  intros ValidAt Base Range fuel. induction fuel as [|fuel IH];
    intros cursor live m final moved Budget Lower Upper Inv Run.
  - rewrite memo_rehash_done in Run by lia. injection Run as Memory Count.
    subst final. exact Inv.
  - assert (Before : U cursor < U base) by lia.
    assert (Next : U (add cursor (W 1)) = U cursor + 1).
    { rewrite add_unsigned,one_unsigned,Z.mod_small; pose proof (U_range cursor); pose proof (U_range base); lia. }
    assert (NextBudget : Z.to_nat (U base - U (add cursor (W 1))) = fuel).
    { rewrite probe_budget_next in Budget by exact Before. injection Budget; auto. }
    rewrite memo_rehash_equation,(proj2 (Z.ltb_lt _ _) Before) in Run.
    destruct (memoRehashLive (memoArray schema) m (memoStamp schema old) cursor) eqn:Live.
    + cbn beta zeta in Run.
      destruct (memo_probe_outcome (words m (tier0 (memoArray schema)))
        (memoRecordWord (memoArray schema) m cursor 1)
        (memoRecordWord (memoArray schema) m cursor 2)
        (memoStamp schema old) base count
        (memoHome (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2) count) (W 0))
        as [Empty|[slot [steps [Free|Hit]]]].
      * change (memoSlotProbe (memoArray schema) m
          (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2)
          (memoStamp schema old) base count = []) in Empty.
        rewrite Empty in Run. discriminate.
      * change (memoSlotProbe (memoArray schema) m
          (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2)
          (memoStamp schema old) base count = [W 0;slot;steps]) in Free.
        rewrite Free,X64Words.eqb_refl in Run. cbn [hd] in Run.
        eapply IH; [exact NextBudget|rewrite Next; lia|rewrite Next; lia| |exact Run].
        exact (AguaLPendingLqMove.move old names levels z base count cursor m slot steps
          ValidAt Base Range Lower Before Inv Live Free).
      * change (memoSlotProbe (memoArray schema) m
          (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2)
          (memoStamp schema old) base count = [W 1;slot;steps]) in Hit.
        rewrite Hit in Run. change (eqb (W 1) (W 0)) with false in Run. discriminate.
    + eapply IH; [exact NextBudget|rewrite Next; lia|rewrite Next; lia|exact Inv|exact Run].
Qed.

Theorem rehash old names levels z base count final moved :
  Valid old names levels z ->
  U base = U (memoBase schema old) + U (memoCount schema old) ->
  MemoRange (memoArray schema) old base count ->
  memoRehash (memoArray schema) (memoStamp schema old) base count
    (memoBase schema old) (W 0) old = Some (final,moved) ->
  Moving old names levels z base count final.
Proof.
  intros Start Base Range Run. pose proof (U_range (memoCount schema old)).
  exact (loop _ _ _ _ _ _ Start Base Range _ (memoBase schema old) (W 0) old final moved eq_refl
    (Z.le_refl _) ltac:(lia)
    (AguaLPendingLqMove.empty old names levels z base count (proj1 Start) Base Range) Run).
Qed.
End AguaLPendingLqRehash.
Print Assumptions
  AguaLPendingLqRehash.loop
  AguaLPendingLqRehash.rehash.
