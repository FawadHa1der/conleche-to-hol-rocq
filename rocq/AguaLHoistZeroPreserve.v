(** Exact zeroing changes only the chosen workspace cells. The name and
    seen memos, allocation frontier and all source data are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaMemoLayout
 AguaLHoistZero AguaLHoistZeroMemory AguaLHoistZeroFrame AguaLHoistFrame AguaLHoistNoteFrame
 AguaLHoistMemoRelation AguaLHoistExecutionState AguaLHoistExprFrame AguaLHoistNoteOutside AguaLPrepFrontWriteMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaMemoLayout
 AguaLHoistZero AguaLHoistZeroMemory AguaLHoistZeroFrame AguaLHoistFrame AguaLHoistMemoRelation
 AguaLHoistExecutionState AguaLHoistNoteOutside AguaLPrepFrontWriteMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistZeroPreserve.
Local Opaque U W add set64.
Theorem arrays n m base index array:array<>tier0 200->
 words(hoistZeroMemory m base index n)array=words m array.
Proof.
 intro Other;revert m index;induction n as[|n IH];intros;[reflexivity|].
 cbn[hoistZeroMemory];rewrite IH;apply words_set64_other;exact Other.
Qed.
Theorem control n m base index address:
 readWord(hoistZeroMemory m base index n)(tier0 1)address=readWord m(tier0 1)address.
Proof. unfold readWord;rewrite arrays by discriminate;reflexivity. Qed.
Theorem frame n m base index:HoistFrame m(hoistZeroMemory m base index n).
Proof.
 revert m index;induction n as[|n IH];intros;[apply AguaLHoistFrame.refl|].
 cbn[hoistZeroMemory];eapply(AguaLHoistFrame.trans m(set64 m(tier0 200)(add base index)(W 0))_);[apply AguaLHoistFrame.array_write;lia|apply IH].
Qed.
Theorem sparse n schema m base index table:
 memoArray schema<>200%nat->HoistSparseRelation schema m table->
 HoistSparseRelation schema(hoistZeroMemory m base index n)table.
Proof.
 intros Other;revert m index;induction n as[|n IH];intros m index Before;[exact Before|].
 cbn[hoistZeroMemory];apply IH,AguaLHoistNoteFrame.memo_store;assumption.
Qed.
Theorem ready n graph nameTable table seen m base index:
 Ready graph nameTable table seen m->Ready graph nameTable table seen(hoistZeroMemory m base index n).
Proof.
 intros[Seen[Meaning[Names Graph]]];split.
 - apply sparse;[discriminate|exact Seen].
 - split;[exact Meaning|split].
   + apply sparse;[discriminate|exact Names].
   + exact(AguaLHoistExprFrame.observed graph m(hoistZeroMemory m base index n)(frame n m base index)Graph).
Qed.
Theorem outside n m target stack total:
 PreparationWorkspace m target stack total->U total=Z.of_nat n->
 Outside target stack total m(hoistZeroMemory m target(W 0)n).
Proof.
 intros[Separate[Small Room]]Total query Away;apply hoist_zero_memory_outside.
 - change(U(W 0))with 0;pose proof(U_range total);lia.
 - change(U(W 0))with 0;destruct Away;[left|right];lia.
Qed.
End AguaLHoistZeroPreserve.
Print Assumptions AguaLHoistZeroPreserve.ready.
Print Assumptions AguaLHoistZeroPreserve.outside.
