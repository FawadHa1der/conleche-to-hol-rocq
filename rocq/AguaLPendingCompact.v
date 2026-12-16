(** Compaction changes the parallel data, leaving both EREC and the
    pending records intact. Check the destination of each bulk copy
    with the array footprint, separately for EREC and control words. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLPendingDecode AguaLPendingReads AguaLPendingSomeFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLPendingDecode AguaLPendingReads AguaLPendingSomeFrame.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingCompact.

Definition compact name := existsb (String.eqb name)
  ["par_compact";
    "fz_0";"fz_1";"fz_2";"fz_3";"fz_4";"fz_5";"fz_6";
    "fz_7";"fz_8";"fz_9";"fz_10";"fz_11";"fz_12";"fz_13";
    "fz_14";"fz_15";"fz_16";"fz_17";"fz_18";"fz_19";"fz_20";
    "fz_21";"fz_22";"fz_23";"fz_24";"fz_25";"fz_26";"fz_27";
    "fz_28";"fz_29";"fz_30";"fz_31";"fz_32";"fz_33";"fz_34";
    "fz_35";"fz_36";"fz_37";"fz_38";"fz_39";"fz_40";"fz_41";
    "fz_42";"fz_43";"fz_44";"fz_45";"fz_46";"fz_47";"fz_48";
    "fz_49";"fz_50";"fz_51";"fz_52";"fz_53";"fz_54";"fz_55";
    "fz_56";"fz_57";"fz_58";"fz_59";"fz_60"].

Lemma compact_safe :
  arrayProgramSafeb 136 compact AguaCheckerSourceProgram = true /\
  arrayProgramSafeb 1 compact AguaCheckerSourceProgram = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke W U.

Theorem compact_pool k args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" args s = Ok (values,t) ->
  erecP (heap t) = erecP (heap s).
Proof.
  intro Run. destruct compact_safe as [Erec Ctrl].
  pose proof (call_array_preserved 136 compact AguaCheckerSourceProgram k
    "par_compact" args s values t (array_program_closed _ _ _ Erec)
    eq_refl Run (tier0 136) eq_refl) as Words.
  pose proof (call_array_preserved 1 compact AguaCheckerSourceProgram k
    "par_compact" args s values t (array_program_closed _ _ _ Ctrl)
    eq_refl Run (tier0 1) eq_refl) as Top.
  unfold erecP, erecTop, readWord. rewrite Words, Top. reflexivity.
Qed.

Theorem compact_decode k args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" args s = Ok (values,t) ->
  forall j, decPend (heap t) j = decPend (heap s) j.
Proof.
  intros Run j.
  destruct (unchanged_call "par_compact" _ _ _ _ _ eq_refl Run) as [_ Records].
  unfold records in Records. unfold decPend.
  rewrite Records, (compact_pool _ _ _ _ _ Run). reflexivity.
Qed.

Theorem compact_queue k args s values t queue :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" args s = Ok (values,t) ->
  (PendR (heap s) queue <-> PendR (heap t) queue).
Proof.
  intro Run.
  destruct (unchanged_call "par_compact" _ _ _ _ _ eq_refl Run) as [Count Records].
  pose proof (compact_pool _ _ _ _ _ Run) as Pool. split.
  - apply (AguaLPendingDecode.frame _ _ _ Count Records).
    rewrite Pool. intros i w At. exact At.
  - apply (AguaLPendingDecode.frame _ _ _ (eq_sym Count) (eq_sym Records)).
    rewrite Pool. intros i w At. exact At.
Qed.
End AguaLPendingCompact.
Print Assumptions
  AguaLPendingCompact.compact_pool
  AguaLPendingCompact.compact_decode
  AguaLPendingCompact.compact_queue.
