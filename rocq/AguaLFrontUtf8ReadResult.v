(** Successful emitter checks supply the destination capacity needed for
    exact readback.  Only the absolute no-wrap cursor invariant is external. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCapacityWords
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLFrontUtf8Model AguaLFrontUtf8ReadFrame AguaLFrontUtf8ReadValue.
Import X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLArenaMemory
  AguaLArenaHandleBitOps AguaLFrontUtf8Model AguaLFrontUtf8ReadFrame AguaLFrontUtf8ReadValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ReadResult.
Definition utf8Tier top:=evalBin BShr top(W 40).
Definition utf8Base top:=evalBin BShl(utf8Tier top)(W 40).
Definition Utf8CursorFits top count cp :=
  U(utf8Base top)<=U(add top count) /\
  U(add top count)+Z.of_nat(List.length(utf8Words cp))<wordModulus.
Local Opaque word byte U W add sub utf8Tier utf8Base utf8Words.
Theorem utf8_put_checked_output m top count cp advanced final :
  Utf8CursorFits top count cp -> utf8PutModel m top count cp=Some(advanced,final) ->
  advanced=add count(W(Z.of_nat(List.length(utf8Words cp)))) /\
  final=utf8Writes m(utf8Tier top)(add top count)(utf8Base top)(utf8Words cp) /\
  U(add top count)-U(utf8Base top)+Z.of_nat(List.length(utf8Words cp))<=
    Z.of_nat(List.length(words m(tierA 0(utf8Tier top)))).
Proof.
  intros [Before Fit] Run;unfold utf8PutModel in Run.
  change(evalBin BShr top(W 40))with(utf8Tier top)in Run.
  change(evalBin BShl(utf8Tier top)(W 40))with(utf8Base top)in Run.
  destruct(U(len64 m(tierA 0(utf8Tier top)))<=?
    U(sub(add(add top count)(W(Z.of_nat(List.length(utf8Words cp))-1)))(utf8Base top)))eqn:Guard;
    [discriminate|].
  injection Run as Count Memory;split;[symmetry;exact Count|split;[symmetry;exact Memory|]].
  apply Z.leb_gt in Guard.
  pose proof(utf8_words_length cp)as Length.
  assert(Last:U(add(add top count)(W(Z.of_nat(List.length(utf8Words cp))-1)))=
    U(add top count)+Z.of_nat(List.length(utf8Words cp))-1).
  { rewrite add_unsigned,(word_constant_value (Z.of_nat(List.length(utf8Words cp))-1))
      by (unfold wordModulus;lia).
    rewrite Z.mod_small by (pose proof(U_range(add top count));lia);lia. }
  rewrite utf8_index_unsigned in Guard by (rewrite Last;lia).
  rewrite Last in Guard;pose proof(observed_length_le (tierA 0(utf8Tier top)) m);lia.
Qed.
Theorem utf8_put_read_value m top count cp advanced final x :
  Utf8CursorFits top count cp -> utf8PutModel m top count cp=Some(advanced,final) ->
  U(add top count)-U(utf8Base top)<=U x<
    U(add top count)-U(utf8Base top)+Z.of_nat(List.length(utf8Words cp)) ->
  readWord final(tierA 0(utf8Tier top))x=
    getD(W 0)(utf8Words cp)(U x-(U(add top count)-U(utf8Base top))).
Proof.
  intros Fits Run Inside;destruct(utf8_put_checked_output m top count cp advanced final Fits Run)
    as [Count [Memory Room]];subst final;destruct Fits as [Before Fit];apply utf8_writes_interval_value;assumption.
Qed.
Theorem utf8_put_read_frame m top count cp advanced final x :
  Utf8CursorFits top count cp -> utf8PutModel m top count cp=Some(advanced,final) ->
  (U x<U(add top count)-U(utf8Base top) \/
    U(add top count)-U(utf8Base top)+Z.of_nat(List.length(utf8Words cp))<=U x) ->
  readWord final(tierA 0(utf8Tier top))x=readWord m(tierA 0(utf8Tier top))x.
Proof.
  intros Fits Run Outside;destruct(utf8_put_checked_output m top count cp advanced final Fits Run)
    as [Count [Memory Room]];subst final;destruct Fits as [Before Fit];apply utf8_writes_interval_frame;assumption.
Qed.
Print Assumptions utf8_put_read_value.
Print Assumptions utf8_put_read_frame.
End AguaLFrontUtf8ReadResult.
