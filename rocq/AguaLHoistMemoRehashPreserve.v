(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** The complete finite rehash preserves its constructive logical invariant.
    Each actual successful move extends exactly the old-slot prefix map. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaMemoLayout
  AguaLArenaMemoProbe AguaLArenaMemoRehashModel AguaLArenaMemoMoveMemory AguaLArenaMemoGrowBounds
  AguaLHoistMemoRelation AguaLHoistMemoRehashInvariant AguaLHoistMemoRehashFacts AguaLHoistMemoRehashMove.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaMemoLayout
  AguaLArenaMemoProbe AguaLArenaMemoRehashModel AguaLArenaMemoMoveMemory AguaLArenaMemoGrowBounds
  AguaLHoistMemoRelation AguaLHoistMemoRehashInvariant AguaLHoistMemoRehashFacts AguaLHoistMemoRehashMove.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoRehashPreserve.
Local Opaque U W add mul eqb.
Theorem hoist_memo_rehash_preserve schema old table newbase newcount :
  HoistSparseRelation schema old table -> U newbase=U (memoBase schema old)+U (memoCount schema old) ->
  MemoRange (memoArray schema) old newbase newcount ->
  forall fuel cursor live m final moved,Z.to_nat (U newbase-U cursor)=fuel ->
    U (memoBase schema old)<=U cursor -> U cursor<=U newbase ->
    HoistMemoRehashInvariant schema old table (memoStamp schema old) (memoBase schema old) newbase newcount cursor m ->
    memoRehash (memoArray schema) (memoStamp schema old) newbase newcount cursor live m=Some(final,moved) ->
    HoistMemoRehashInvariant schema old table (memoStamp schema old) (memoBase schema old) newbase newcount newbase final.
Proof.
  intros Relation Base Range fuel;induction fuel as [|fuel IH];intros cursor live m final moved Budget Lower Upper Inv Run.
  - assert (Equal:cursor=newbase) by (apply U_injective;lia);subst cursor.
    rewrite memo_rehash_done in Run by lia;injection Run as Memory Count;subst final;exact Inv.
  - assert (Before:U cursor<U newbase) by lia.
    assert (Next:U (add cursor (W 1))=U cursor+1).
    { rewrite add_unsigned,one_unsigned,Z.mod_small;pose proof (U_range cursor);pose proof (U_range newbase);lia. }
    assert (NextBudget:Z.to_nat (U newbase-U (add cursor (W 1)))=fuel).
    { rewrite probe_budget_next in Budget by exact Before;injection Budget;auto. }
    rewrite memo_rehash_equation,(proj2 (Z.ltb_lt _ _) Before) in Run.
    destruct (memoRehashLive (memoArray schema) m (memoStamp schema old) cursor) eqn:Live.
    + cbn beta zeta in Run.
      destruct (memo_probe_outcome (words m (tier0 (memoArray schema)))
        (memoRecordWord (memoArray schema) m cursor 1) (memoRecordWord (memoArray schema) m cursor 2)
        (memoStamp schema old) newbase newcount
        (memoHome (memoRecordWord (memoArray schema) m cursor 1) (memoRecordWord (memoArray schema) m cursor 2) newcount) (W 0))
        as [Empty|[slot [steps [Free|Hit]]]].
      * change (memoSlotProbe (memoArray schema) m (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2) (memoStamp schema old) newbase newcount=[]) in Empty.
        rewrite Empty in Run;discriminate.
      * change (memoSlotProbe (memoArray schema) m (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2) (memoStamp schema old) newbase newcount=[W 0;slot;steps]) in Free.
        rewrite Free,X64Words.eqb_refl in Run;cbn [hd] in Run.
        eapply IH;[exact NextBudget|rewrite Next;lia|rewrite Next;lia| |exact Run].
        exact (hoist_memo_rehash_move schema old table newbase newcount cursor m slot steps Relation Base Range Lower Before Inv Live Free).
      * change (memoSlotProbe (memoArray schema) m (memoRecordWord (memoArray schema) m cursor 1)
          (memoRecordWord (memoArray schema) m cursor 2) (memoStamp schema old) newbase newcount=[W 1;slot;steps]) in Hit.
        rewrite Hit in Run;change (eqb (W 1) (W 0)) with false in Run;discriminate.
    + eapply IH;[exact NextBudget|rewrite Next;lia|rewrite Next;lia| |exact Run].
      apply (hoist_memo_rehash_skip schema old table (memoStamp schema old) (memoBase schema old) newbase newcount cursor m Range Before Inv Live).
Qed.
Print Assumptions hoist_memo_rehash_preserve.
End AguaLHoistMemoRehashPreserve.
