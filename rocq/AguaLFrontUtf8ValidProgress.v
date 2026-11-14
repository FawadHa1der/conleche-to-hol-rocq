(** The actual validator's continued character step consumes a positive
    number of available bytes, without wrapping its endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
 AguaLFrontUtf8CharCode AguaLFrontUtf8CharScalar AguaLFrontUtf8CharRange AguaLFrontUtf8CharDecode
 AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontUtf8ValidCode.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
 AguaLFrontUtf8CharCode AguaLFrontUtf8CharScalar AguaLFrontUtf8CharRange AguaLFrontUtf8CharDecode
 AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontUtf8ValidCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidProgress.
Local Opaque word byte U W B UB add sub eqb.
Theorem utf8_valid_step_progress m classes index ending next:
 U index<U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) -> U ending+4<wordModulus ->
 utf8ValidStepModel m classes index ending=ValidNext next -> U index<U next /\ U next<=U ending.
Proof.
 intros Inside Bound Room Step;unfold utf8ValidStepModel in Step.
 pose proof(escape_scan_bounds m classes ending index ltac:(lia))as Scan.
 remember(escapeScan m classes ending index)as cursor eqn:Cursor;unfold utf8ValidTailModel in Step.
 destruct(U cursor<?U ending)eqn:Before.
 - apply Z.ltb_lt in Before;rewrite(utf8_char_scalar m cursor ending Before Bound Room)in Step.
   destruct(charScalar(frontRemaining m ending cursor))as[[cp size]|]eqn:Scalar;cbn[charScalarWords snd]in Step.
   + destruct(eqb(W size)(W 0))eqn:Zero;[discriminate|].
     injection Step as Next;subst next.
     destruct(char_scalar_range _ cp size Scalar)as[CP[Size Length]].
     pose proof(front_remaining_length m ending cursor ltac:(lia)Bound)as Remaining.
     rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia).
     rewrite Z.mod_small by(pose proof(U_range cursor);pose proof(U_range ending);lia);lia.
   + rewrite X64Words.eqb_refl in Step;discriminate.
 - apply Z.ltb_ge in Before;injection Step as Next;subst next;lia.
Qed.
End AguaLFrontUtf8ValidProgress.
Print Assumptions AguaLFrontUtf8ValidProgress.utf8_valid_step_progress.
