(** The exact physical escape decoder's source bridge proves strict
    cursor progress without adding a speculative lookahead-room premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontUtf8Advance AguaLFrontUtf8CharModel
 AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontSourceUnescapeIteration.
Import ListNotations X64Words AguaL AguaLFrontUtf8Advance AguaLFrontUtf8CharModel
 AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontSourceUnescapeIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeProgress.
Local Opaque word byte U W add eqb utf8ValidModel unescapeDecodeModel utf8InputByte.
Theorem unescape_iteration_progress fuel m classes index start ending next run:
 U start<=U index ->U index<U ending ->U ending<=Z.of_nat(List.length(bytes m 243)) ->
 unescapeIterationModel fuel m classes index start ending=Some(UnescapeNext next run) ->
 U index<U next /\ U run<=U next /\ U next<=U ending.
Proof.
 intros Start Inside Bound Step;unfold unescapeIterationModel in Step.
 destruct(eqb(utf8InputByte m index)(W 92))eqn:Slash.
 - unfold unescapeSlashModel in Step.
   destruct(utf8ValidModel fuel m classes start index)as[value|]eqn:Valid;[|discriminate].
   destruct(eqb value(W 0));[discriminate|].
   destruct(unescapeDecodeModel m ending index)as[cursor|]eqn:Decode;[|discriminate].
   injection Step as Next Run;subst next run.
   pose proof(source_unescape_next_bounds m ending index cursor Bound Inside Slash Decode);lia.
 - injection Step as Next Run;subst next run.
   rewrite utf8_advance_unsigned by(pose proof(U_range ending);lia);lia.
Qed.
End AguaLFrontSourceUnescapeProgress.
Print Assumptions AguaLFrontSourceUnescapeProgress.unescape_iteration_progress.
