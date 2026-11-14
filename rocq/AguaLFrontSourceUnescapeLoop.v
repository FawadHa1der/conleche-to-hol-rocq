(** The complete actual finite loop preserves the source raw-prefix
    validity invariant. Its normal endpoint is the supplied ending cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
  AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontSourceUnescapeState AguaLFrontSourceUnescapeIteration Scan.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
  AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontSourceUnescapeState AguaLFrontSourceUnescapeIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeLoop.
Local Opaque word byte U W add unescapeIterationModel sourceUnescapeState.
Theorem source_unescape_loop fuel m index start ending result :
  U start<=U index<=U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  Z.of_nat(List.length(bytes m 243))<wordModulus -> U ending+4<wordModulus ->
  unescapeLoopModel fuel m asciiClasses index start ending=Some result ->
  match result with UnescapeRejected=>sourceUnescapeState m start index ending=false
  |UnescapeEnd last run=>last=ending /\
    sourceUnescapeState m start index ending=Scan.validUTF8(frontRemaining m ending run)end.
Proof.
  revert index start result;induction fuel as[|fuel IH];intros index start result Order End Length Room Run;[discriminate|].
  cbn[unescapeLoopModel]in Run.
  assert(Size:U(len8 m 243)=Z.of_nat(List.length(bytes m 243))).
  { unfold len8;apply word_constant_value;lia. }
  destruct((U index<?U(len8 m 243))&&(U index<?U ending))eqn:Guard.
  - apply andb_true_iff in Guard;destruct Guard as[_ Before];apply Z.ltb_lt in Before.
    destruct(unescapeIterationModel fuel m asciiClasses index start ending)as[step|]eqn:Step;[|discriminate].
    pose proof(source_unescape_iteration fuel m index start ending step ltac:(lia)Before End Room Step)as Source.
    destruct step as[|next run].
    + injection Run as Result;subst result;exact Source.
    + destruct Source as[Bounds Same].
      pose proof(IH next run result Bounds End Length Room Run)as After.
      destruct result as[|last finish];[rewrite Same;exact After|destruct After as[Last Value];split;[exact Last|rewrite Same;exact Value]].
  - assert(Same:index=ending).
    { apply U_injective;rewrite Size in Guard;apply andb_false_iff in Guard;
      destruct Guard as[Guard|Guard];apply Z.ltb_ge in Guard;lia. }
    injection Run as Result;subst result index;split;[reflexivity|apply source_unescape_end].
Qed.
Print Assumptions source_unescape_loop.
End AguaLFrontSourceUnescapeLoop.
