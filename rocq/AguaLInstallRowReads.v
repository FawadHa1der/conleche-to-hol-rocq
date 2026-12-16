(** Dispatch reads the prepared declaration table even after earlier
    declarations have run. Keep the actual calls and ordered suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLProtectedArray
  AguaLInstallFoldOrdered AguaLInstallStepGoCode AguaLInstallationCount
  AguaCheckerSourceProgram AguaCheckerInstallDeclGuard AguaCheckerInstallStepPrefix
  AguaCheckerInstallStepGoEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLProtectedArray
  AguaLInstallFoldOrdered AguaLInstallStepGoCode AguaLInstallationCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallRowReads.

(** These are the same word addresses as the masked-name proof. Their
    equality to DECL fields uses no declaration or name-graph invariants. *)
Local Lemma row_base index :
  add (W 1) (mul (W 8) index) = declRowBase index.
Proof. unfold declRowBase. f_equal. unfold mul. f_equal. apply Z.mul_comm. Qed.

Local Lemma tag_index index :
  add (W 1) (mul (W 8) index) = declField index 0.
Proof. unfold declField. rewrite add_zero. apply row_base. Qed.

Local Lemma name_index index :
  add (W 2) (mul (W 8) index) = declField index 1.
Proof.
  unfold declField. rewrite <- row_base.
  rewrite (X64CompilerBin.add_comm (add (W 1) (mul (W 8) index)) (W 1)), <- add_assoc.
  reflexivity.
Qed.

Definition table m := words m (tier0 67).
Local Opaque AguaCheckerSourceProgram exec invoke U W step.

Lemma preserved k name args start results last :
  allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args start = Ok (results,last) ->
  table (heap last) = table (heap start).
Proof.
  intros Safe Run.
  exact (call_array_preserved 67 allowed AguaCheckerSourceProgram k name args start results last
    (array_program_closed 67 allowed AguaCheckerSourceProgram array_safe) Safe Run (tier0 67) eq_refl).
Qed.

Lemma field_read prepared m index pos addr x :
  table m = table prepared ->
  addr = declField index pos ->
  ld64 m (tier0 67) addr = Ok x ->
  x = readWord prepared (tier0 67) (declField index pos).
Proof.
  intros Same Address Read. subst addr. unfold table in Same.
  unfold ld64 in Read. rewrite Same in Read. unfold readWord, getD.
  destruct (getZ (words prepared (tier0 67)) (U (declField index pos))) as [v|];
    [|discriminate Read].
  injection Read as Equal. exact (eq_sym Equal).
Qed.

(** The same guard and installation call lead to the concrete dispatcher.
    The two successful loads take place in the reset heap. *)
Definition Dispatch prepared index acc start values last :=
  exists f guardStart checked middle actionStart returned actionFinal
    k countedValues counted flushedValues flushed scratchValues opened goStart actionValues actionEnd j resetValues reset tag rawName sig done,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram f)
      "and_pin_ok" [index] guardStart = Ok (checked,middle) /\
    hd (W 0) checked <> W 0 /\ heap guardStart = heap start /\ heap actionStart = heap middle /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram f)
      "install_step" [index;acc] actionStart = Ok (returned,actionFinal) /\
    values = [hd (W 0) returned] /\ heap last = heap actionFinal /\
    f = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_cnt" [] (State (heap actionStart) (localsInit [index;acc])) = Ok (countedValues,counted) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "flush_caches" [] (setLocs counted [2%nat] countedValues) = Ok (flushedValues,flushed) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_enter" [] (setLocs flushed [6%nat] flushedValues) = Ok (scratchValues,opened) /\
    goStart = setLocs opened [6%nat] scratchValues /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step_go" [index;acc] goStart = Ok (actionValues,actionEnd) /\
    k = Datatypes.S j /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram j)
      "iw_reset" [] (State (heap goStart) (localsInit [index;acc])) = Ok (resetValues,reset) /\
    table (heap reset) = table prepared /\
    ld64 (heap reset) (tier0 67) (add (W 1) (mul (W 8) index)) = Ok tag /\
    ld64 (heap reset) (tier0 67) (add (W 2) (mul (W 8) index)) = Ok rawName /\
    tag = readWord prepared (tier0 67) (declField index 0) /\
    rawName = readWord prepared (tier0 67) (declField index 1) /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram j)
      (dispatch "pin_in" "check_decl" "install_value")
      (setLoc (setLoc (setLocs reset [6%nat] resetValues) 2 tag)
        3 (evalBin BAnd rawName (W 4294967295))) = Ok (sig,done) /\
    actionValues = retVal sig /\ heap actionEnd = heap done.

Theorem dispatch_reads prepared fuel index acc start values last :
  table (heap start) = table prepared ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [index;acc] start = Ok (values,last) ->
  Dispatch prepared index acc start values last.
Proof.
  intros Before Run.
  destruct (checker_install_decl_guard _ _ _ _ _ _ Run)
    as (f & guardStart & checked & middle & actionStart & returned & actionFinal &
        _ & Begin & Guard & Pass & Middle & Action & Values & Last & _).
  destruct (checker_install_step_prefix _ _ _ _ _ _ Action)
    as (k & countedValues & counted & flushedValues & flushed & scratchValues &
        opened & actionValues & actionEnd & Fuel & Count & Flush & Scratch & Go).
  destruct (checker_install_step_go_entry _ _ _ _ _ _ Go)
    as (j & resetValues & reset & tag & rawName & sig & done &
        Next & Reset & Tag & Name & Select & Result & End).
  assert (Same : table (heap reset) = table prepared).
  { exact (eq_trans (preserved _ "iw_reset" _ _ _ _ eq_refl Reset)
      (eq_trans (preserved _ "scratch_enter" _ _ _ _ eq_refl Scratch)
      (eq_trans (preserved _ "flush_caches" _ _ _ _ eq_refl Flush)
      (eq_trans (preserved _ "tbl_cnt" _ _ _ _ eq_refl Count)
      (eq_trans (f_equal table Middle)
      (eq_trans (preserved _ "and_pin_ok" _ _ _ _ eq_refl Guard)
      (eq_trans (f_equal table Begin) Before))))))). }
  exists f,guardStart,checked,middle,actionStart,returned,actionFinal,
    k,countedValues,counted,flushedValues,flushed,scratchValues,opened,
    (setLocs opened [6%nat] scratchValues),actionValues,actionEnd,
    j,resetValues,reset,tag,rawName,sig,done.
  split; [exact Guard|]. split; [exact Pass|]. split; [exact Begin|]. split; [exact Middle|].
  split; [exact Action|]. split; [exact Values|]. split; [exact Last|]. split; [exact Fuel|].
  split; [exact Count|]. split; [exact Flush|]. split; [exact Scratch|]. split; [reflexivity|].
  split; [exact Go|]. split; [exact Next|]. split; [exact Reset|]. split; [exact Same|].
  split; [exact Tag|]. split; [exact Name|].
  split; [exact (field_read _ _ _ _ _ _ Same (tag_index index) Tag)|].
  split; [exact (field_read _ _ _ _ _ _ Same (name_index index) Name)|].
  split; [exact Select|]. split; [exact Result|]. exact (f_equal heap End).
Qed.

Definition AtIndex prepared i limit result final :=
  exists fuel start acc values middle,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat i);acc] start = Ok (values,middle) /\
    Dispatch prepared (W (Z.of_nat i)) acc start values middle /\
    Ordered AguaCheckerSourceProgram "install_decl_step" (Datatypes.S i) limit
      (hd (W 0) values) (heap middle) result final.

Theorem ordered_reads prepared lo hi acc first result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc first result final ->
  table first = table prepared ->
  forall i, (lo <= i < hi)%nat -> AtIndex prepared i hi result final.
Proof.
  intro Order. induction Order as [n a m|
    n limit a m fuel start values middle result last Less Begin Call Tail IH];
    intros Before i Inside.
  - lia.
  - assert (Entry : table (heap start) = table prepared)
      by exact (eq_trans (f_equal table Begin) Before).
    destruct (Nat.eq_dec i n) as [Here|Later].
    + subst i. exists fuel,start,a,values,middle.
      exact (conj Call (conj (dispatch_reads _ _ _ _ _ _ _ Entry Call) Tail)).
    + apply IH.
      * exact (eq_trans (preserved _ "install_decl_step" _ _ _ _ eq_refl Call) Entry).
      * lia.
Qed.

End AguaLInstallRowReads.
Print Assumptions AguaLInstallRowReads.ordered_reads.
