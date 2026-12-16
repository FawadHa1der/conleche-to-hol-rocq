(** Carry the declaration words and parameter vector from the prepared
    heap to a deferred install. The DLP scan covers recursive calls,
    masked stores and bulk copies in the actual source program. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLInstallationCount AguaLInstallRowReads AguaLErecCiWrites AguaLFrontParamPutValues
  AguaLEnvRecCi AguaLEnvInstallValue AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLErecCiWrites AguaLFrontParamPutValues AguaLEnvRecCi AguaLEnvInstallValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallDataFrame.

Definition dlpWriters :=
  ["apply_decl";"apply_dline";"apply_ind";"builtin_prelude";"check";"check_a";
   "decl_cv";"dind_alloc";"front_line";"front_run";"ind_caps";"ind_ctor";
   "ind_cv";"ind_rec";"ind_rules";"ind_rules_go";"ind_type";"inst_ctors";
   "inst_recs";"inst_types";"install_ind_d";"lp_put";"parse_rule_d";
   "pre_apply_decl";"pre_apply_dline";"pre_apply_ind";"pre_decl_cv";
   "pre_front_line";"pre_front_run";"pre_ind_ctor";"pre_ind_cv";"pre_ind_rec";
   "pre_ind_type";"pre_inst_ctors";"pre_inst_recs";"pre_inst_types";
   "pre_install_ind_d";"pre_lp_put"].

Definition dlpSafe name := negb (existsb (String.eqb name) dlpWriters).
Definition allowed name := AguaLInstallationCount.allowed name && dlpSafe name.

Lemma dlp_safe : arrayProgramSafeb 68 dlpSafe AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma selected :
  forallb allowed ["intern_all_pins";"install_decl_step";"and_pin_ok";"tbl_cnt";
                   "flush_caches";"scratch_enter";"iw_reset"] = true.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke U W.

Definition Frame m t :=
  words t (tier0 67) = words m (tier0 67) /\
  words t (tier0 68) = words m (tier0 68).

Lemma refl m : Frame m m.
Proof. split; reflexivity. Qed.

Lemma trans m s t : Frame m s -> Frame s t -> Frame m t.
Proof.
  intros [A B] [C D]. exact (conj (eq_trans C A) (eq_trans D B)).
Qed.

Theorem preserved k name args s values t :
  allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Frame (heap s) (heap t).
Proof.
  unfold allowed. intros Safe Run. apply andb_true_iff in Safe as [Rows Dlp].
  split.
  - exact (AguaLInstallRowReads.preserved k name args s values t Rows Run).
  - exact (call_array_preserved 68 dlpSafe AguaCheckerSourceProgram k name args s values t
      (array_program_closed 68 dlpSafe AguaCheckerSourceProgram dlp_safe)
      Dlp Run (tier0 68) eq_refl).
Qed.

Lemma decl m t index offset : Frame m t -> declWord t index offset = declWord m index offset.
Proof.
  intros [Rows _]. unfold declWord, readWord. rewrite Rows. reflexivity.
Qed.

Lemma params m t base count : Frame m t -> paramWords t base count = paramWords m base count.
Proof.
  intros [_ Dlp]. unfold paramWords. apply map_ext. intro n.
  unfold readWord. rewrite Dlp. reflexivity.
Qed.

Theorem group m t index vk :
  Frame m t -> installedGroup t index vk = installedGroup m index vk.
Proof.
  intro Same. unfold installedGroup, headerAt, valueAt, levelArgs.
  rewrite (decl m t index 2 Same), (decl m t index 3 Same), (decl m t index 4 Same),
    (decl m t index 5 Same), (decl m t index 6 Same), (params m t _ _ Same).
  reflexivity.
Qed.

End AguaLInstallDataFrame.
Print Assumptions AguaLInstallDataFrame.preserved AguaLInstallDataFrame.group.
