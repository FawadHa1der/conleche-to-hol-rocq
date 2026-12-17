(** Specialize the actual inlined traversal after the reader has
    returned. Both the reader's results and the recursive arguments
    are the registers of the retained trace. The recursive invocation
    remains explicit at every source depth, including zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCheckLoadedIntern
  AguaLCheckLoadedNames AguaCheckerInlinedProgram X64RomEqRun
  X64RomVectorMemory X64RomVectorStore X64RomVectorTail.
Import ListNotations X64Words X64 AguaLCheckLoadedIntern AguaLCheckLoadedNames
  X64RomEqRun X64RomVectorMemory X64RomVectorStore X64RomVectorTail.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomVectorSource.
Local Opaque AguaCheckerInlinedProgram.

Definition VectorSource m out z :=
  forall k,
    let values := [regs (machine out) RAX; regs (machine out) RDI] in
    let next := afterRead (W 0) (W 51) (W 1) values m in
    AguaL.step AguaCheckerInlinedProgram (AguaL.exec AguaCheckerInlinedProgram k)
      storeRest next =
    resume AguaCheckerInlinedProgram k [4%nat] (AguaL.Return [AguaL.Var 4])
      (AguaL.setHeap next (vectorHeap m))
      (AguaL.run AguaCheckerInlinedProgram k "rom_names_to"
        [regs (machine z) RDI; regs (machine z) R8; regs (machine z) R9] (vectorHeap m)).

Theorem vector_source b G m v out s ticks z :
  RomEqResult b G m v out -> Stored b G m (machine out) s ->
  TailResult b G m (machine out) ticks z -> VectorSource m out z.
Proof.
  intros Eq Store Tail k. cbn zeta.
  rewrite (eq_handle _ _ _ _ _ Eq), (eq_cursor _ _ _ _ _ Eq),
    (tr_cursor _ _ _ _ _ _ Tail), (tr_count _ _ _ _ _ _ Tail), (tr_index _ _ _ _ _ _ Tail).
  pose proof (checked_vector k (W 0) (W 51) (W 1) [W 67108864; W 12] m) as Source.
  cbn zeta in Source. rewrite (st_bound _ _ _ _ _ Store) in Source. exact Source.
Qed.
End X64RomVectorSource.
Print Assumptions X64RomVectorSource.vector_source.
