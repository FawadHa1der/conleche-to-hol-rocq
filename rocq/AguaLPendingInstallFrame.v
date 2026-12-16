(** Keep the read-only ROM alongside the declaration and pin arrays.
    The generated checker uses word stores exclusively. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import AguaL AguaLNoByteWrites AguaCheckerSourceProgram AguaCheckerByteFrame
  AguaLInstallationCount AguaLInstallDataFrame AguaLPendingPinFrame.
Import AguaL AguaLNoByteWrites AguaLPendingPinFrame.
Unset Implicit Arguments.
Module AguaLPendingInstallFrame.

Local Opaque AguaCheckerSourceProgram exec invoke.

Lemma preserved k name args s vals t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name args s = Ok (vals,t) ->
  bytes (heap t) 244 = bytes (heap s) 244.
Proof.
  intro Run. exact (checker_source_byte_frame k name args s vals t Run 244%nat).
Qed.

Definition Live base m := Frame base m /\ bytes m 244 = bytes base 244 /\
  words m (tier0 68) = words base (tier0 68).

Lemma keep name k args s values t base :
  AguaLInstallDataFrame.allowed name = true -> safe name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Live base (heap s) -> Live base (heap t).
Proof.
  intros Data Pins Run [Arrays [ROM Dlp]].
  pose proof (AguaLInstallDataFrame.preserved _ _ _ _ _ _ Data Run) as Fresh.
  unfold AguaLInstallDataFrame.allowed in Data. apply andb_true_iff in Data as [Rows _].
  split; [exact (preserve _ _ _ _ _ _ _ Rows Pins Run Arrays)|].
  exact (conj (eq_trans (preserved _ _ _ _ _ _ Run) ROM) (eq_trans (proj2 Fresh) Dlp)).
Qed.
End AguaLPendingInstallFrame.
Print Assumptions AguaLPendingInstallFrame.preserved AguaLPendingInstallFrame.keep.
