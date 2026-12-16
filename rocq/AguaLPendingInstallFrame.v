(** Keep the read-only ROM alongside the declaration and pin arrays.
    The generated checker uses word stores exclusively. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaL AguaLNoByteWrites AguaCheckerSourceProgram AguaCheckerByteFrame
  AguaLInstallationCount AguaLPendingPinFrame.
Import AguaL AguaLNoByteWrites AguaLPendingPinFrame.
Unset Implicit Arguments.
Module AguaLPendingInstallFrame.

Local Opaque AguaCheckerSourceProgram exec invoke.

Lemma preserved k name args s vals t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name args s = Ok (vals,t) ->
  bytes (heap t) 244 = bytes (heap s) 244.
Proof.
  intro Run. exact (checker_source_byte_frame k name args s vals t Run 244).
Qed.

Definition Live base m := Frame base m /\ bytes m 244 = bytes base 244.

Lemma keep name k args s values t base :
  AguaLInstallationCount.allowed name = true -> safe name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Live base (heap s) -> Live base (heap t).
Proof.
  intros Rows Pins Run [Arrays ROM]. split.
  - exact (preserve _ _ _ _ _ _ _ Rows Pins Run Arrays).
  - exact (eq_trans (preserved _ _ _ _ _ _ Run) ROM).
Qed.
End AguaLPendingInstallFrame.
Print Assumptions AguaLPendingInstallFrame.preserved AguaLPendingInstallFrame.keep.
