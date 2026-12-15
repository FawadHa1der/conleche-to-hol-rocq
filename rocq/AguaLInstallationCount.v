(** Resolve the installation limit in the same residual execution used
    by the frontend. Array 67 holds the declaration count. The closed
    set of pin callees cannot write that array, even via bulk copies. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaCheckerSourceProgram AguaCheckerEntryAfterFrontend AguaLInstallFoldOrdered
  AguaLPendingMarker.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLPendingMarker AguaLInstallFoldOrdered.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallationCount.

Definition writers :=
  ["apply_decl";"apply_dline";"apply_ind";"builtin_prelude";"check";"check_a";
   "decl_push";"front_line";"front_run";"install_ind_d";"pre_apply_decl";
   "pre_apply_dline";"pre_apply_ind";"pre_front_line";"pre_front_run";
   "pre_install_ind_d";"prep_back";"prep_back_rec";"prepare_prelude"].
Definition allowed name := negb (existsb (String.eqb name) writers).

Lemma array_safe : arrayProgramSafeb 67 allowed AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram checkerAfterPreparation exec invoke U W.
Lemma limit_read k s pins pinned limit :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "intern_all_pins" [] s = Ok (pins,pinned) ->
  ld64 (heap pinned) (tier0 67) (W 0) = Ok limit ->
  limit = readWord (heap s) (tier0 67) (W 0).
Proof.
  intros Call Read.
  pose proof (call_array_preserved 67 allowed AguaCheckerSourceProgram k
    "intern_all_pins" [] s pins pinned
    (array_program_closed 67 allowed AguaCheckerSourceProgram array_safe)
    eq_refl Call (tier0 67) eq_refl) as Unchanged.
  unfold ld64 in Read. rewrite Unchanged in Read. unfold readWord, getD.
  destruct (getZ (words (heap s) (tier0 67)) (U (W 0))) as [n|]; [|discriminate].
  injection Read as Same. now rewrite Same.
Qed.

(** Keep both the successful call at the selected index and the suffix
    of this very fold, through to its terminal accumulator and heap. *)
Definition Visit n endIndex result final :=
  exists fuel start acc returned middle,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat n);acc] start = Ok (returned,middle) /\
    Ordered AguaCheckerSourceProgram "install_decl_step" (Datatypes.S n) endIndex
      (hd (W 0) returned) (heap middle) result final.

Lemma at_index lo hi acc m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  forall i, (lo <= i < hi)%nat -> Visit i hi result final.
Proof.
  intro Order. induction Order as [index accumulator start|
    index limit accumulator initial fuel start values mid result last Before Heap Call Trace IH];
    intros i Inside.
  - lia.
  - destruct (Nat.eq_dec i index) as [Same|Later].
    + subst i. exists fuel,start,accumulator,values,mid. exact (conj Call Trace).
    + apply IH. lia.
Qed.

Definition Traversal k s last len :=
  exists pins pinned acc folded packed compacted,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] s = Ok (pins,pinned) /\
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;W (Z.of_nat len);W 0]
      (setLoc (setLocs pinned [2%nat] pins) 3 (W (Z.of_nat len))) = Ok ([acc],folded) /\
    Ordered AguaCheckerSourceProgram "install_decl_step" 0 len (W 0)
      (heap pinned) acc (heap folded) /\
    (forall i, (i < len)%nat -> Visit i len acc (heap folded)) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc]) = Ok (packed,compacted) /\
    last = setLocs compacted [2%nat] packed.

Theorem traversal k s sig last len :
  U (readWord (heap s) (tier0 67) (W 0)) = Z.of_nat len ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    checkerAfterPreparation s = Ok (sig,last) ->
  Traversal k s last len.
Proof.
  intros Size Run.
  destruct (AguaLPendingMarker.tail _ _ _ _ Run)
    as [(pins & pinned & limit & acc & folded & packed & compacted &
         Intern & Read & Fold & Order & Pack & Last) _].
  rewrite <- (limit_read _ _ _ _ _ Intern Read) in Size.
  rewrite Size, Nat2Z.id in Order.
  assert (Limit : limit = W (Z.of_nat len)) by (rewrite <- Size, W_U; reflexivity).
  rewrite Limit in Read, Fold.
  exists pins,pinned,acc,folded,packed,compacted.
  split; [exact Intern|]. split; [exact Read|]. split; [exact Fold|].
  split; [exact Order|]. split; [|exact (conj Pack Last)].
  intros i Inside. exact (at_index _ _ _ _ _ _ Order i ltac:(lia)).
Qed.
End AguaLInstallationCount.
Print Assumptions AguaLInstallationCount.traversal.
