(** Recover the actual visibility increment through all four installation
    calls. The outstanding cases are isolated at the immediate check_decl
    invocation. They do not include any definition, theorem or opaque body. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SourceInstallSkel X64Words X64CompilerBin
  AguaL AguaLStage AguaCheckerSourceProgram AguaCheckerInstallDeclGuard
  AguaCheckerInstallStepGoEntry AguaLInstallStepSuffix AguaLInstallBranchTrace
  AguaLInstallSelectedCall AguaLInstallSourceSelection AguaLPendingSourceOrder
  AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingChoice AguaLPendingBranch AguaLPendingEnvPush
  AguaLPendingCheckDecl.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLInstallBranchTrace AguaLInstallSelectedCall AguaLPendingSourceOrder
  AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingChoice.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMachineStep.

Local Opaque AguaCheckerSourceProgram exec invoke U W X64Words.eqb Name_mem.

Definition Exceptional base i d v : Prop :=
  match d with
  | DeclDefn _ _ _ | DeclThm _ _ | DeclOpaque _ _ => True
  | _ => forall k start results done,
      Live base (heap start) ->
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "check_decl" [W (Z.of_nat i);v] start = Ok (results,done) ->
      U (hd (W 0) results) = U v + Z.of_nat (List.length (SourceInstallSkel.predictSlots d))
  end.

Lemma one_slot d :
  eligible d = true -> Z.of_nat (List.length (SourceInstallSkel.predictSlots d)) = 1.
Proof. destruct d; cbn [eligible]; intro Selected; first [discriminate|reflexivity]. Qed.

Lemma immediate base i d v fuel s values t :
  ContextAt base i d -> Live base (heap s) -> Exceptional base i d v ->
  eligible d = false ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl" [W (Z.of_nat i);v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + Z.of_nat (List.length (SourceInstallSkel.predictSlots d)).
Proof.
  intros Source Before Other Direct Run.
  pose proof (AguaLPendingCheckDecl.tag base i d Source) as Tag.
  destruct d as [cv|cv body hint|cv body|cv body|kind|infos params|kind cv].
  - exact (Other fuel s values t Before Run).
  - exact (AguaLPendingCheckDecl.selected base i v fuel s values t (proj1 Before) (or_introl Tag) Run).
  - discriminate Direct.
  - exact (AguaLPendingCheckDecl.selected base i v fuel s values t (proj1 Before) (or_intror Tag) Run).
  - exact (Other fuel s values t Before Run).
  - exact (Other fuel s values t Before Run).
  - exact (Other fuel s values t Before Run).
Qed.

Lemma branch_frame base k entry start ci vk defer :
  Branch AguaCheckerSourceProgram k "pin_in" entry start ci vk defer ->
  Live base (heap entry) ->
  Live base (heap start).
Proof.
  intros Trace F. destruct Trace as
    [values called Two Run|Two Three|values called Two Three Four Run|Two Three Four].
  - exact (AguaLPendingInstallFrame.keep "pin_in" _ _ _ _ _ base eq_refl eq_refl Run F).
  - exact F.
  - exact (AguaLPendingInstallFrame.keep "pin_in" _ _ _ _ _ base eq_refl eq_refl Run F).
  - exact F.
Qed.

Lemma dispatch base i d v fuel s values t :
  ContextAt base i d -> Live base (heap s) -> Exceptional base i d v ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step_go" [W (Z.of_nat i);v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + Z.of_nat (List.length (SourceInstallSkel.predictSlots d)).
Proof.
  intros Source Before Other Run.
  destruct (checker_install_step_go_entry _ _ _ _ _ _ Run)
    as (k & replies & reset & tag & rawName & signal & last &
        _ & Reset & Tag & Name & Dispatch & Values & _).
  pose proof (AguaLPendingInstallFrame.keep "iw_reset" _ _ _ _ _ base eq_refl eq_refl Reset Before) as After.
  destruct (AguaLPendingPinFrame.entry base (W (Z.of_nat i)) reset replies tag rawName (proj1 After) Tag Name)
    as (Array & TagAt & NameAt).
  destruct (AguaLInstallBranchTrace.execution AguaCheckerSourceProgram k
    "pin_in" "check_decl" "install_value" _ _ _ Dispatch)
    as (start & ci & vk & defer & Trace & Selected).
  assert (Choice : defer = eligible d).
  { destruct Source as (names & levels & raw & RowAt & Stores & Closed & Pins).
    exact (AguaLPendingBranch.eligible_flag names levels base raw i d k _ start ci vk defer
      RowAt Stores Closed Pins Array TagAt NameAt Trace). }
  pose proof (branch_frame base _ _ _ _ _ _ Trace After) as StartFrame.
  destruct (branch_arguments _ _ _ _ _ _ _ _ Trace) as [Index View].
  cbn [setLocs setLoc locals Nat.eqb] in Index, View.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Reset) in Index, View.
  cbn [locals localsInit nth] in Index, View.
  rewrite Values. destruct defer; destruct Selected as (returns & called & Call & Signal & _);
    rewrite Index, View in Call; rewrite Signal.
  - rewrite (one_slot d (eq_sym Choice)).
    exact (AguaLPendingEnvPush.install_value _ _ _ _ _ _ _ _ Call).
  - exact (immediate base i d v k start returns called Source StartFrame Other (eq_sym Choice) Call).
Qed.

Lemma action base i d v fuel s values t :
  ContextAt base i d -> Live base (heap s) -> Exceptional base i d v ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step" [W (Z.of_nat i);v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + Z.of_nat (List.length (SourceInstallSkel.predictSlots d)).
Proof.
  intros Source First Other Run.
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Run)
    as (k & counts & counted & flushes & flushed & scratch & opened & results &
        acted & replies & done & _ & Count & Flush & Scratch & Go & _ & Values & _ & _).
  pose proof (AguaLPendingInstallFrame.keep "tbl_cnt" _ _ _ _ _ base eq_refl eq_refl Count First) as F1.
  pose proof (AguaLPendingInstallFrame.keep "flush_caches" _ _ _ _ _ base eq_refl eq_refl Flush F1) as F2.
  pose proof (AguaLPendingInstallFrame.keep "scratch_enter" _ _ _ _ _ base eq_refl eq_refl Scratch F2) as F3.
  rewrite Values. exact (dispatch base i d v k (setLocs opened [6%nat] scratch) results acted Source F3 Other Go).
Qed.

Theorem increment base i d v fuel s values last :
  ContextAt base i d -> Live base (heap s) -> Exceptional base i d v ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [W (Z.of_nat i);v] s = Ok (values,last) ->
  U (hd (W 0) values) = U v + Z.of_nat (List.length (SourceInstallSkel.predictSlots d)).
Proof.
  intros Source First Other Run.
  destruct (checker_install_decl_guard _ _ _ _ _ _ Run)
    as (k & guardStart & checked & middle & actionStart & returned & done &
        _ & Start & Guard & _ & Middle & Install & Values & _ & _).
  assert (F : Live base (heap actionStart)).
  { rewrite Middle. apply (AguaLPendingInstallFrame.keep "and_pin_ok" _ _ _ _ _ base eq_refl eq_refl Guard).
    rewrite Start. exact First. }
  rewrite Values. exact (action base i d v k actionStart returned done Source F Other Install).
Qed.

End AguaLPendingMachineStep.
Print Assumptions AguaLPendingMachineStep.immediate AguaLPendingMachineStep.dispatch
  AguaLPendingMachineStep.increment.
