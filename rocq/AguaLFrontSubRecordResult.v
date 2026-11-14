(** The complete actual record entry inherits successful fuel independence,
    including opening-brace rejection and the initialized local frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSubRecordLoop
 AguaLFrontSubRecordUnique AguaLFrontSubRecordExecution.
Import ListNotations X64Words AguaL AguaLFrontSubRecordLoop
 AguaLFrontSubRecordUnique AguaLFrontSubRecordExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordResult.
Theorem sub_record_model_unique fuel fuel' value m origin kind required values values':
 subRecordModel fuel value m origin kind required=Some values ->
 subRecordModel fuel' value m origin kind required=Some values' ->values=values'.
Proof.
 unfold subRecordModel;destruct((U origin<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U origin))))(W 123));[|congruence].
 destruct(subRecordFuel fuel value(setLoc(setLoc(State m(localsInit[origin;kind;required]))3(add origin(W 1)))4(W 1)))
 as[[output last]|]eqn:First;
 destruct(subRecordFuel fuel' value(setLoc(setLoc(State m(localsInit[origin;kind;required]))3(add origin(W 1)))4(W 1)))
 as[[output' last']|]eqn:Second;
 cbn[option_map fst];intros Run Other;try discriminate.
 pose proof(sub_record_unique _ _ _ _ _ _ First Second);congruence.
Qed.
End AguaLFrontSubRecordResult.
Print Assumptions AguaLFrontSubRecordResult.sub_record_model_unique.
