(** The shared expression state plus physical separation of writable local
    slots. This invariant is preserved by the concrete local-update frame,
    including allocation-selected register writes and tier-cache updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership AguaL AguaLOperands
  AguaLTemps AguaLCompileExpr AguaLExprContract AguaLCompileContext AguaLArithmetic AguaLTier AguaLHeapView
  AguaLCommandRegisters AguaLAllocationFacts AguaLLocalTarget AguaLLocalUpdate AguaLLocalState AguaLAssignmentCommand
  AguaLTableState AguaLTableStateFrames AguaLEvaluationState.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership AguaLOperands
  AguaLTemps AguaLCompileExpr AguaLExprContract AguaLCompileContext AguaLArithmetic AguaLTier AguaLHeapView
  AguaLCommandRegisters AguaLAllocationFacts AguaLLocalTarget AguaLLocalUpdate AguaLLocalState AguaLAssignmentCommand
  AguaLTableState AguaLTableStateFrames AguaLEvaluationState.
Set Implicit Arguments.
Module AguaLStackState.
Record StackState c t w l d budget : Prop := {
  stack_evaluation : EvaluationState c t w l d budget;
  stack_separate : forall x,(x<localsCount c)%nat -> TableSafe c t w l d (localRegion c x d)
}.
Lemma locals_owned c l d x : LocalsAt c l d -> (x<localsCount c)%nat -> localOwned c x d.
Proof.
  intros Locals X; specialize (Locals x X); unfold localOwned,localValue,localRM in *.
  destruct (lookupAlloc x (allocation c)); [exact I|]. cbn [operandValue] in Locals.
  destruct (load 8 (dmem d) (addr d (localSlot x))); [eexists; reflexivity|discriminate].
Qed.
Lemma table_safe_union c t w l d A B : TableSafe c t w l d A -> TableSafe c t w l d B -> TableSafe c t w l d (union A B).
Proof.
  intros SafeA SafeB; constructor.
  - intros a Dom; destruct (safe_table_bytes SafeA a Dom) as [AL [AB AC]],(safe_table_bytes SafeB a Dom) as [BL [BB BC]].
    split; [intros i I [Q|Q]; [exact (AL i I Q)|exact (BL i I Q)]|split].
    + intros i I [Q|Q]; [exact (AB i I Q)|exact (BB i I Q)].
    + intros i I [Q|Q]; [exact (AC i I Q)|exact (BC i I Q)].
  - intros a Dom; destruct (safe_table_words SafeA a Dom) as [AL [AH [AB AC]]],(safe_table_words SafeB a Dom) as [BL [BH [BB BC]]].
    split; [intros i I [Q|Q]; [exact (AL i I Q)|exact (BL i I Q)]|split].
    + intros i I [Q|Q]; [exact (AH i I Q)|exact (BH i I Q)].
    + split; [intros i I [Q|Q]; [exact (AB i I Q)|exact (BB i I Q)]|].
      intros j J i I [Q|Q]; [exact (AC j J i I Q)|exact (BC j J i I Q)].
  - intros g X j J [Q|Q]; [exact (safe_table_globals SafeA X J Q)|exact (safe_table_globals SafeB X J Q)].
  - intros j J [Q|Q]; [exact (safe_table_rom SafeA J Q)|exact (safe_table_rom SafeB J Q)].
Qed.
Lemma assignment_table_free c x : ~assignmentRegisters c x R15.
Proof.
  intros [Pool|[Scratch|[_ Eq]]].
  - destruct (@pool_no_reserved c R15 Pool) as [_ [_ [_ Not]]]; apply Not; reflexivity.
  - unfold scratch in Scratch; intuition discriminate.
  - unfold oneReg in Eq; discriminate.
Qed.
Lemma local_table_free c x : AllocationGood c -> ~localRegisters c x R15.
Proof.
  intros Good; unfold localRegisters; destruct (lookupAlloc x (allocation c)) as [r|] eqn:X; [|tauto].
  unfold oneReg; intro Eq; subst r; destruct (@allocation_reserved c Good x R15 X) as [_ [_ [Not _]]]; apply Not; reflexivity.
Qed.
Theorem stack_after_local_update c t w l l' d u budget x e value : StackState c t w l d budget ->
  (x<localsCount c)%nat -> (tempsE e<=budget)%nat -> AguaL.heap l'=AguaL.heap l ->
  AssignmentResult c x e d value u -> LocalsAt c l' u -> CachedTier (exprContext c) l' u -> Keeps d u ->
  StackState c t w l' u budget.
Proof.
  intros State X Bound Heap Update Locals Cache Keep; pose proof (stack_evaluation State) as Eval.
  pose proof (evaluation_allocation Eval) as Good; pose proof (local_update_frame Update) as F.
  assert (SP : regs u RSP=regs d RSP).
  { apply (full_regs F); intros [A|A]; [exact (@assignment_stack_free c x A)|exact (@local_stack_free c x Good A)]. }
  assert (TableFree : ~regUnion (assignmentRegisters c x) (localRegisters c x) R15).
  { intros [A|A]; [exact (@assignment_table_free c x A)|exact (@local_table_free c x Good A)]. }
  assert (Safe : TableSafe c t w l d (union (footprint (exprContext c) d e 0) (localRegion c x d))).
  { apply table_safe_union; [|exact (stack_separate State X)].
    eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold footprint; apply temp_mono; lia. }
  constructor.
  - constructor.
    + eapply table_state_heap; [exact Heap|eapply table_state_fullFrame; [exact (evaluation_table Eval)|exact Safe|exact F|exact TableFree]].
    + exact Locals.
    + exact Good.
    + exact Cache.
    + exact (evaluation_fit Eval).
    + rewrite SP; eapply reserves_keeps; [exact (evaluation_reserved Eval)|exact Keep].
    + rewrite SP; eapply table_safe_heap; [exact Heap|eapply table_safe_fullFrame; [exact (evaluation_separate Eval)|exact F|exact TableFree]].
  - intros y Y; rewrite (@localRegion_fullFrame _ _ c y d u F ltac:(intros [A|A];
      [exact (@assignment_stack_free c x A)|exact (@local_stack_free c x Good A)])).
    eapply table_safe_heap; [exact Heap|eapply table_safe_fullFrame; [exact (stack_separate State Y)|exact F|exact TableFree]].
Qed.
Print Assumptions stack_after_local_update.
End AguaLStackState.
