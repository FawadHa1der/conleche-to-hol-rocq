(** Exact decomposition of upstream trampoline into the independently
    proved save/push/setup/load/CALL/status/finish blocks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaLCompileExpr AguaLCompileContext AguaLCompileValues AguaLCompileProgram
  AguaLTrampolineSave AguaLTrampolinePush AguaLTrampolineSetup AguaLEntryLoad AguaLTrampolineFinish.
Import ListNotations X64Words X64 X64Parse AguaLCompileExpr AguaLCompileContext AguaLCompileValues AguaLCompileProgram
  AguaLTrampolineSave AguaLTrampolinePush AguaLTrampolineSetup AguaLEntryLoad AguaLTrampolineFinish.
Open Scope string_scope.
Open Scope list_scope.
Module AguaLTrampolineParts.
Definition statusCode entry := [Instruction (Call (functionLabel entry));Instruction (Jump "ca_ok");
  Label "ca_exhausted";movRI RDX (W 1);Instruction (Jump "ca_finish");
  Label "ca_error";movRI RBX (W 0);Label "ca_abort";movRR RAX RBX;movRI RDX (W 2);Label "ca_finish"].
Definition successCode t entry c := [Label "ca_ok"]++loadRes (trampolineContext t entry) 0 c (AguaLTable.AguaLTable.nres t-c)%nat++
  [movRI RDX (W 0);Instruction (Jump "ca_finish")].
Definition enteringCode t np := saveCode t np++pushCode++setupCode t++entryLoad t np.
Theorem trampoline_parts t entry c np : trampoline t entry c np=
  [Label "ca_enter"]++enteringCode t np++burnFuel++statusCode entry++finishCode t np++successCode t entry c.
Proof.
  unfold trampoline,enteringCode,saveCode,pushCode,setupCode,entryLoad,burnFuel,statusCode,finishCode,
    AguaLTrampolineRestore.AguaLTrampolineRestore.restoreSaved,successCode.
  cbn [app]; reflexivity.
Qed.
Lemma status_length entry : List.length (statusCode entry)=11%nat.
Proof. reflexivity. Qed.
Lemma finish_length t np : List.length (finishCode t np)=9%nat.
Proof. reflexivity. Qed.
Lemma entering_length t np : List.length (enteringCode t np)=(12+List.length (entryLoad t np))%nat.
Proof. unfold enteringCode; rewrite !length_app; reflexivity. Qed.
Print Assumptions trampoline_parts.
End AguaLTrampolineParts.
