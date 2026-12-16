(** Connect the checked return offsets to ten actual interner owners.
    The optional initial guards and dec_len/name_get calls preserve
    both the scratch flag and cursor. Bounds checks, the name digit
    loop and the workspace copy preserve the returned offset local. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLArenaPool AguaLProtectedControlCell AguaLPendingBlockPrepare
  AguaLPendingDriver AguaLPendingScratchPool AguaLPendingSliceOwners
  AguaLPendingSliceBypass AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceReturns AguaCheckerSourceProgram AguaCheckerSourcePart025
  AguaCheckerSourcePart032 AguaCheckerSourcePart033 AguaCheckerSourcePart037
  AguaCheckerSourcePart055.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLArenaPool
  AguaLProtectedControlCell AguaLPendingDriver AguaLPendingScratchPool
  AguaLPendingSliceOwners AguaLPendingSliceBypass AguaLPendingSliceCursor
  AguaLPendingSliceDirect AguaLPendingSliceReturns.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceProducers.
Local Notation P := AguaCheckerSourceProgram.
Definition first name := existsb (String.eqb name) ["name_get";"nsp_find";"dec_len"].
Lemma cells : ControlClosed (W 0) first P /\ ControlClosed (W 1) first P.
Proof. split;apply control_program_closed;vm_compute;reflexivity. Qed.

Inductive Derives : stmt -> Prop :=
| Use j rest name args tail :
    source name = true -> interner name = false ->
    existsb (Nat.eqb j) rest = false ->
    follows j false tail = true ->
    Derives (Seq (Call (j::rest) name args) tail)
| Before c tail :
    silent c = true ->
    controlSafeb (W 0) first c = true -> controlSafeb (W 1) first c = true ->
    Derives tail -> Derives (Seq c tail).
Definition producers name := existsb (String.eqb name)
  ["intern_ls_iw";"name_rec";"name_rec_i";"nat_div_lit";
   "node_const";"pre_node_const";"node_lit";"pre_node_lit";
   "node_lit_str";"pre_node_lit_str"].
Lemma pinned name fd : producers name = true -> lookup P name = Some fd -> Derives (body fd).
Proof.
  intros Pick Find. unfold producers in Pick. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst name. cbn [List.In] in Names.
  repeat destruct Names as [<-|Names]; try contradiction.
  - change (Some AguaCheckerSourceFn0822 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1049 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1050 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Before; [reflexivity|reflexivity|reflexivity|]. apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1063 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1212 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Before; [reflexivity|reflexivity|reflexivity|]. apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1777 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Before; [reflexivity|reflexivity|reflexivity|]. apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1214 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1778 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1215 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Before; [reflexivity|reflexivity|reflexivity|]. apply Use; reflexivity.
  - change (Some AguaCheckerSourceFn1779 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Before; [reflexivity|reflexivity|reflexivity|]. apply Use; reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma frame k c s t :
  controlSafeb (W 0) first c = true -> controlSafeb (W 1) first c = true ->
  Cursor (heap s) -> step P (exec P k) c s = Ok (Normal,t) -> Cursor (heap t).
Proof.
  intros Top Off Cur Run. rewrite <- exec_unroll in Run.
  assert (T : poolTop (heap t) = poolTop (heap s)).
  { exact (exec_control_preserved _ _ P _ (proj1 cells) c s Normal t Top Run). }
  assert (F : Flag (heap t) = Flag (heap s)).
  { exact (exec_control_preserved _ _ P _ (proj2 cells) c s Normal t Off Run). }
  unfold Cursor. rewrite T,F. exact Cur.
Qed.
Lemma output k j rest name args s t :
  source name = true -> existsb (Nat.eqb j) rest = false ->
  Cursor (heap s) -> step P (exec P k) (Call (j::rest) name args) s = Ok (Normal,t) ->
  Saved j false t.
Proof.
  intros Chosen Next Cur Run. cbn [step] in Run.
  destruct (bind_ok Run) as [ws [_ More]].
  destruct (bind_ok More) as [[vs mid] [CallAt Done]].
  injection Done as Last. subst t.
  unfold Saved. rewrite setLocs_heap.
  cbn [addr setLocs]. rewrite (AguaLPendingBlockPrepare.slots _ _ _ _ Next).
  cbn [locals setLoc]. rewrite Nat.eqb_refl.
  exact (returned_low _ _ _ _ _ _ Chosen Cur CallAt).
Qed.
Lemma established c k s : Derives c -> Cursor (heap s) -> Verified k c s.
Proof.
  intro Code. revert s.
  induction Code as [j rest name args tail Src Other Once Follow|
    c tail Quiet Top Off Code IH]; intros s Cur.
  - split.
    + cbn [Verified]. rewrite Other. exact I.
    + intros t Run. exact (follow k j false tail t Follow (output _ _ _ _ _ _ _ Src Once Cur Run)).
  - split; [exact (quiet k c s Quiet)|]. intros t Run.
    exact (IH t (frame _ _ _ _ Top Off Cur Run)).
Qed.
Theorem covered : Covers producers.
Proof.
  intros owner fd k s Pick Find _ Cur.
  exact (established (body fd) k s (pinned _ _ Pick Find) Cur).
Qed.
Definition selected owner := direct owner || producers owner.
Theorem combined : Covers selected.
Proof.
  intros owner fd k s Pick Find Small Cur. unfold selected in Pick.
  apply orb_true_iff in Pick as [A|B].
  - exact (AguaLPendingSliceDirect.covered _ _ _ _ A Find Small Cur).
  - exact (covered _ _ _ _ B Find Small Cur).
Qed.
Theorem remaining input pins m :
  AtEntries input pins selected -> Rest input pins m selected -> Remaining input pins m.
Proof. exact (AguaLPendingSliceCursor.reduce _ _ _ _ combined). Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> AtEntries input pins selected -> Rest input pins m selected -> Ready m.
Proof.
  intros Hand At Other.
  exact (AguaLPendingSliceOwners.ready _ _ _ _ Hand (remaining _ _ _ At Other)).
Qed.
End AguaLPendingSliceProducers.
Print Assumptions AguaLPendingSliceProducers.cells AguaLPendingSliceProducers.pinned
  AguaLPendingSliceProducers.established AguaLPendingSliceProducers.combined
  AguaLPendingSliceProducers.remaining AguaLPendingSliceProducers.ready.
