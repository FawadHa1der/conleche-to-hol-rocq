(** Determine the returned flag of install_step_go from the prepared
    declaration, including the live pin test on definition and opaque
    branches. Each application uses the result of the same invocation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNameStores AguaLPreparedSourceRows AguaLRomNamesPins
  AguaCheckerReservedNameValues AguaCheckerSourceProgram AguaCheckerInstallStepGoEntry
  AguaLInstallStepGoCode AguaLInstallSelectedCall AguaLInstallBranchTrace
  AguaLPendingSourceOrder AguaLPendingPinFrame AguaLPendingBranch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNameStores AguaLPreparedSourceRows AguaLRomNamesPins
  AguaLInstallSelectedCall AguaLPendingSourceOrder AguaLPendingPinFrame.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingChoice.

Definition ContextAt base i d :=
  exists names levels raw,
    Row levels base raw i d /\ NameStores names base /\
    nameScratchOpen names = false /\
    NamesPinned base (W 1) checkerReservedPrimaryNames.

Lemma different : X64Words.eqb (W 1) (W 0) = false.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke step W U X64Words.eqb.

Lemma flag k a b defer start signal last :
  SelectedCall AguaCheckerSourceProgram k "check_decl" "install_value"
    a b defer start signal last ->
  X64Words.eqb (hd (W 0) (tl (retVal signal))) (W 0) = negb defer.
Proof.
  destruct defer; intros (values & called & _ & -> & _).
  - exact different.
  - exact (X64Words.eqb_refl _).
Qed.

Theorem result base i d v fuel s values t :
  ContextAt base i d -> Frame base (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step_go" [W (Z.of_nat i);v] s = Ok (values,t) ->
  X64Words.eqb (hd (W 0) (tl values)) (W 0) = negb (eligible d).
Proof.
  intros (names & levels & raw & RowAt & Stores & Closed & Pins) Before Call.
  destruct (checker_install_step_go_entry _ _ _ _ _ _ Call)
    as (k & replies & reset & tag & rawName & signal & last &
        _ & Reset & Tag & Name & Dispatch & Values & _).
  pose proof (preserve "iw_reset" _ _ _ _ _ base eq_refl eq_refl Reset Before) as After.
  destruct (entry base (W (Z.of_nat i)) reset replies tag rawName After Tag Name)
    as (Array & TagAt & NameAt).
  destruct (AguaLInstallBranchTrace.execution AguaCheckerSourceProgram k
    "pin_in" "check_decl" "install_value" _ _ _ Dispatch)
    as (start & ci & vk & defer & Branch & Selected).
  pose proof (AguaLPendingBranch.eligible_flag names levels base raw i d k
    _ start ci vk defer RowAt Stores Closed Pins Array TagAt NameAt Branch) as Choice.
  rewrite Values, <- Choice. exact (flag _ _ _ _ _ _ _ Selected).
Qed.

End AguaLPendingChoice.
Print Assumptions AguaLPendingChoice.result.
