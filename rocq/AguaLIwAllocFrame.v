(** Actual workspace allocations retain every frontend array and source row.
    The high control write publishes the exact nonwrapping new frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontHighControlFrame AguaLIwAlloc.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontHighControlFrame AguaLIwAlloc.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLIwAllocFrame.
Theorem iw_alloc_high_control m base amount:HighControlFrame m(iwAllocMemory m base amount).
Proof. unfold iwAllocMemory;apply high_control_write;change(128<=200);lia. Qed.
Theorem iw_alloc_workspace m base amount:words(iwAllocMemory m base amount)(tier0 200)=words m(tier0 200).
Proof. apply(high_control_arrays _ _(iw_alloc_high_control m base amount));discriminate. Qed.
Theorem iw_alloc_control_other m base amount index:W 200<>index->
 readWord(iwAllocMemory m base amount)(tier0 1)index=readWord m(tier0 1)index.
Proof. intro Other;unfold iwAllocMemory;apply read_word_set64_index;exact Other. Qed.
Theorem iw_alloc_new_frontier m base amount:
 bound(W 200)(words m(tier0 1))=true->U base+U amount<wordModulus->
 U(readWord(iwAllocMemory m base amount)(tier0 1)(W 200))=U base+U amount.
Proof.
 intros Room Small;unfold iwAllocMemory;rewrite read_word_here by exact Room.
 rewrite add_unsigned;apply Z.mod_small;pose proof(U_range base);pose proof(U_range amount);lia.
Qed.
End AguaLIwAllocFrame.
Print Assumptions AguaLIwAllocFrame.iw_alloc_new_frontier.
