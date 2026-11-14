(** Pool readback for a checked plain run.  The actual copy guards and
    scan bounds discharge both endpoint bounds of the generic copy lemma. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
  AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunFacts
  AguaLFrontCopyReadFrame AguaLFrontCopyReadValue.
Import X64Words AguaL AguaLArenaMemory AguaLFrontEscapeRun AguaLFrontEscapeRunChecks
  AguaLFrontEscapeRunFacts AguaLFrontCopyReadFrame AguaLFrontCopyReadValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeRunRead.
Local Opaque word byte U W add sub scanN.
Theorem escape_run_read_value m classes tier base ending index count x :
  EscapeRunChecked m classes tier base ending index count ->
  Z.of_nat(List.length(words m(tierA 0 tier)))<wordModulus ->
  U(add base count)<=U x< U(add base count)+U(escapeScan m classes ending index)-U index ->
  readWord(escapeRunMemory m classes tier base ending index count)(tierA 0 tier)x=
    W(UB(getD(B 0)(bytes m 243)(U index+U x-U(add base count)))).
Proof.
  intros [Order [End [Dest Input]]] Fits Inside.
  unfold blockBound in Dest;apply Z.leb_le in Dest.
  unfold escapeRunMemory;apply copy8w_read_value;
    rewrite Z2Nat.id by apply(U_range _);
    rewrite escape_run_count in * by exact Order;
    pose proof(escape_scan_bounds m classes ending index Order);
    pose proof(U_range ending);lia.
Qed.
Theorem escape_run_read_frame m classes tier base ending index count x :
  EscapeRunChecked m classes tier base ending index count ->
  Z.of_nat(List.length(words m(tierA 0 tier)))<wordModulus ->
  (U x<U(add base count) \/ U(add base count)+U(escapeScan m classes ending index)-U index<=U x) ->
  readWord(escapeRunMemory m classes tier base ending index count)(tierA 0 tier)x=readWord m(tierA 0 tier)x.
Proof.
  intros [Order [End [Dest Input]]] Fits Outside.
  unfold blockBound in Dest;apply Z.leb_le in Dest.
  unfold escapeRunMemory;apply copy8w_read_frame;
    rewrite Z2Nat.id by apply(U_range _);
    rewrite escape_run_count in * by exact Order;lia.
Qed.
Print Assumptions escape_run_read_value.
Print Assumptions escape_run_read_frame.
End AguaLFrontEscapeRunRead.
