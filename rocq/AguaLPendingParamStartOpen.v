(** Five of the eight intern_param callers run after
    scratch_enter. Add the ten procedures missing from the
    earlier slice-writer closure and recheck all incoming calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLProtectedControlCell AguaLPendingSliceTrace AguaLPendingSliceCursor
  AguaLPendingSliceScratch AguaLPendingLqPath AguaLPendingPersistentCode.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLProtectedControlCell AguaLPendingSliceTrace AguaLPendingSliceCursor
  AguaLPendingSliceScratch AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartOpen.
Local Notation P := AguaCheckerSourceProgram.

Definition extra f := existsb (String.eqb f)
  ["list_ty_ok";"lv_intern";"lv_sub_int";"param_levels_go";"sl_memo";
   "sle_go";"slp_go";"sls_go";"str_param_sort";"struct_elim_level"].
Definition source f := negb (outside f) || extra f.
Fixpoint edges owner c := match c with
  | Seq a b | Ite _ a b => edges owner a && edges owner b
  | While _ a => edges owner a
  | Call _ f _ => negb (extra f) || source owner
  | _ => true
  end.
Definition program_ok (p:program) := forallb (fun d =>
  (negb (extra (fst d)) || unchanged (fst d)) && edges (fst d) (body (snd d))) p.
Lemma verified : program_ok P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma root_extra : extra "check_a" = false.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke outside unchanged extra.
Lemma lookup_ok p : program_ok p = true -> forall f fd, lookup p f = Some fd ->
  (negb (extra f) || unchanged f) && edges f (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find; [discriminate|].
  cbn [program_ok forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Find as Eq. subst fd. exact Head.
  - exact (IH Tail _ _ Find).
Qed.
Lemma reach fuel initial owner k c s : site fuel initial owner k c s ->
  edges owner c = true /\ (extra owner = true -> Inside c s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - pose proof (lookup_ok _ verified _ _ Lookup) as Static.
    apply andb_true_iff in Static as [_ Body]. split;[exact Body|].
    intro Bad. rewrite root_extra in Bad. discriminate Bad.
  - destruct IH as [E Keep]. cbn [edges] in E. apply andb_true_iff in E as [A B].
    split;[exact A|]. intro Yes. destruct (Keep Yes) as [Good Open].
    cbn [controlSafeb] in Good. apply andb_true_iff in Good as [C D]. exact (conj C Open).
  - destruct IH as [E Keep]. cbn [edges] in E. apply andb_true_iff in E as [A B].
    split;[exact B|]. intro Yes. destruct (Keep Yes) as [Good Open].
    cbn [controlSafeb] in Good. apply andb_true_iff in Good as [C D].
    exact (conj D (preserve k c s mid (conj C Open) Prefix)).
  - destruct IH as [E Keep]. cbn [edges] in E. apply andb_true_iff in E as [A B].
    split;[destruct b;assumption|]. intro Yes. destruct (Keep Yes) as [Good Open].
    cbn [controlSafeb] in Good. apply andb_true_iff in Good as [C D].
    split;[destruct b;assumption|exact Open].
  - exact IH.
  - destruct IH as [E Keep]. split;[exact E|]. intro Yes.
    exact (conj (proj1 (Keep Yes)) (preserve k c s mid (Keep Yes) Prefix)).
  - pose proof (lookup_ok _ verified _ _ Lookup) as Static.
    apply andb_true_iff in Static as [Stable Body]. split;[exact Body|].
    intro Yes. rewrite Yes in Stable. destruct IH as [Edge Keep].
    cbn [edges] in Edge. rewrite Yes in Edge.
    change (source owner = true) in Edge. unfold source in Edge.
    apply orb_true_iff in Edge as [Previous|Here].
    + apply negb_true_iff in Previous.
      exact (conj (AguaLPendingSliceScratch.closed name fd Stable Lookup) (AguaLPendingSliceScratch.opened _ _ _ _ _ _ Parent Previous)).
    + exact (conj (AguaLPendingSliceScratch.closed name fd Stable Lookup) (proj2 (Keep Here))).
Qed.
Theorem flag fuel initial owner k c s :
  site fuel initial owner k c s -> extra owner = true ->
  AguaLPendingPersistentCode.opened (heap s).
Proof. intros Path Yes. exact (proj2 (proj2 (reach _ _ _ _ _ _ Path) Yes)). Qed.
End AguaLPendingParamStartOpen.
