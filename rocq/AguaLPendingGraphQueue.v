(** The installation suffix reads the table count and may append one
    pending record. The three PEND words live outside the graph stores.
    CTL[130] is separate from every graph counter, mode and generation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLReadOnlyCalls
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLPendingAppend AguaLPendingSomeFrame
  AguaLPendingGraphBoundary AguaLPendingGraphState AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceState AguaLReadOnlyCalls
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphBoundary AguaLPendingGraphState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphQueue.

Lemma table_read_only :
  readOnlyProgramb AguaLPendingSomeFrame.tableCalls AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.

Theorem count k nt s vs t x :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_grown" [nt] s = Ok (vs,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof.
  intro Run.
  pose proof (read_only_call AguaLPendingSomeFrame.tableCalls AguaCheckerSourceProgram
    k "tbl_grown" [nt] s vs t (read_only_program_closed _ _ table_read_only)
    eq_refl Run) as Same.
  subst t. exact (fun H => H).
Qed.

Lemma payload_reads m c g i v :
  Reads m (AguaLPendingAppend.payload m c g i v).
Proof.
  split.
  - intro kind. constructor.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + intros u _. reflexivity.
    + intro u. destruct kind; split; reflexivity.
  - split; [|split; [|split]]; intro u; reflexivity.
Qed.

Lemma ctl_frame m i w :
  ~ Protected i -> Frame m (set64 m (tier0 1) i w).
Proof.
  intro Outside. constructor.
  - apply size_set64.
  - intros j Inside. apply read_word_set64_index. intro Same. subst j. exact (Outside Inside).
  - intros a Other. apply words_set64_other. exact Other.
Qed.

Lemma count_outside : ~ Protected (W 130).
Proof. unfold Protected. vm_compute. intuition discriminate. Qed.

Theorem push x m g i v :
  Observed x m -> Observed x (AguaLPendingAppend.pendPushMem m g i v).
Proof.
  intro Before. unfold AguaLPendingAppend.pendPushMem. cbn zeta.
  apply (framed x _ _ (ctl_frame _ _ _ count_outside)).
  exact (AguaLPendingGraphState.read x _ _
    (payload_reads m (readWord m (tier0 1) (W 130)) g i v) Before).
Qed.

End AguaLPendingGraphQueue.
Print Assumptions AguaLPendingGraphQueue.count AguaLPendingGraphQueue.push.
