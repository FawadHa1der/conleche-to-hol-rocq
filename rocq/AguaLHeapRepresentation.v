(** Machine observation ignores undeclared source arrays.  The full source
    heap can therefore replace its finite restriction after the interpreter
    correspondence has been established. *)
From ConLeche Require Import AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome AguaLHeapRestriction.
Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome AguaLHeapRestriction.
Set Implicit Arguments.
Module AguaLHeapRepresentation.
Theorem heap_memrel G m n d : HeapEq (layoutTable G) m n -> MemRel G m d -> MemRel G n d.
Proof.
  intros Eq Memory; constructor.
  - intros a Dom; rewrite <- (heap_eq_bytes Eq a Dom); apply (mem_size8 Memory),Dom.
  - intros a Dom; rewrite <- (heap_eq_words Eq a Dom); apply (mem_size64 Memory),Dom.
  - intros a Dom i value At; rewrite <- (heap_eq_bytes Eq a Dom) in At; eapply mem_get8; eauto.
  - intros a Dom i value At; rewrite <- (heap_eq_words Eq a Dom) in At; eapply mem_get64; eauto.
  - exact (mem_limit Memory).
  - exact (mem_base Memory).
  - exact (mem_length Memory).
  - exact (mem_halves Memory).
  - exact (mem_rom Memory).
  - exact (mem_stack Memory).
  - exact (mem_result Memory).
  - intros g Bound; rewrite <- (heap_eq_globals Eq g); apply (mem_global Memory),Bound.
Qed.
Theorem heap_program_outcome G r s d : RunEq (layoutTable G) r s -> ProgramOutcome G r d -> ProgramOutcome G s d.
Proof.
  intros Eq [Fuel|Outcome]; [left; exact Fuel|right].
  destruct r as [[vs m]|e],s as [[ws n]|f]; cbn [RunEq] in Eq; try contradiction.
  - destruct Eq as [<- Heap]; destruct Outcome as [Status [Values Memory]].
    split; [exact Status|split; [exact Values|eapply heap_memrel; eauto]].
  - subst f; exact Outcome.
Qed.
Print Assumptions heap_program_outcome.
End AguaLHeapRepresentation.
