(** The real inlined check dispatcher with MODE=3. Expose the exact
    invocation of check_a and preserve every callee error. The result
    register is read by the generated Return even if the callee returns
    an empty list. No successful callee premise is required. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaCheckerInlinedPart005.
Import ListNotations X64Words.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckModeThree.

Definition finishCheck (r:AguaL.result (list word * AguaL.state)) :=
  match r with
  | AguaL.Ok (vs,t) =>
      AguaL.Ok (AguaL.Returned [hd (W 0) vs],AguaL.setLoc t 0 (hd (W 0) vs))
  | AguaL.Error e => AguaL.Error e
  end.

Definition SelectCheckA m argument :=
  forall p fuel ls,
    AguaL.exec p (Datatypes.S fuel) (AguaL.body AguaCheckerInlinedFn0173) (AguaL.State m ls) =
    finishCheck (AguaL.invoke p (AguaL.exec p fuel) "check_a" [argument] (AguaL.State m ls)).

Local Opaque AguaL.invoke.
Theorem generated_check_mode_three m : AguaL.globals m 8 = W 3 -> SelectCheckA m (W 0).
Proof.
  intros Mode p fuel ls.
  cbn [AguaL.exec AguaL.body AguaCheckerInlinedFn0173 AguaL.step AguaL.evalC
       AguaL.evalE AguaL.evalArgs AguaL.heap AguaL.bind AguaL.evalCmp].
  rewrite Mode. change (eqb (W 3) (W 1)) with false.
  cbn [AguaL.bind AguaL.heap]. rewrite Mode.
  change (eqb (W 3) (W 3)) with true.
  cbn [AguaL.bind].
  destruct (AguaL.invoke p (AguaL.exec p fuel) "check_a" [W 0] (AguaL.State m ls))
    as [[values t]|e]; reflexivity.
Qed.
End AguaLCheckModeThree.
Print Assumptions AguaLCheckModeThree.generated_check_mode_three.
