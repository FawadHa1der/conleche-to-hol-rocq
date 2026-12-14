(** The first anonymous interning call succeeds on the actual presized
    heap in both staged programs, without a successful-run premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCheckLoadedPresize
  AguaLCheckLoadedReader AguaLCheckLoadedIntern AguaLCheckModeProgram
  AguaLCommonNanon AguaLCheckLoadedNanon AguaLCheckLoadedNanonPush
  AguaCheckerInlinedProgram AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLCheckLoadedPresize
  AguaLCheckLoadedReader AguaLCheckLoadedIntern AguaLCheckModeProgram
  AguaLCommonNanon AguaLCheckLoadedNanon AguaLCheckLoadedNanonPush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedAnonymous.

Local Opaque AguaCheckerInlinedProgram AguaCheckerSourceProgram presized nanonPushed.
Theorem anonymous_inlined input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k)) "intern_nanon" []
    (presized input pins) = Ok ([W 0],nanonPushed input pins).
Proof. rewrite run_first_intern_nanon, run_nanon_push. reflexivity. Qed.

Theorem anonymous_original input pins k :
  run AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)) "intern_nanon" []
    (presized input pins) = Ok ([W 0],nanonPushed input pins).
Proof. rewrite <- anonymous_run. apply anonymous_inlined. Qed.

Theorem reader_after_push input pins k :
  firstReaderResult input pins (Datatypes.S (Datatypes.S k)) =
  bodyResult (resume AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    [2%nat;3%nat] afterParent (tagged (presized input pins) (W 0) (W 1))
    (Ok ([W 0;W 2],nanonPushed input pins))).
Proof. unfold firstReaderResult. rewrite anonymous_inlined. reflexivity. Qed.

End AguaLCheckLoadedAnonymous.
Print Assumptions AguaLCheckLoadedAnonymous.anonymous_inlined.
Print Assumptions AguaLCheckLoadedAnonymous.anonymous_original.
Print Assumptions AguaLCheckLoadedAnonymous.reader_after_push.
