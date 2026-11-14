(** Every nonzero actual closing-quote value lies between the incoming
    cursor and the represented input endpoint, for any physical byte array. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
 AguaLFrontStrCloseCode AguaLFrontStrCloseProgress AguaLFrontStrCloseValue.
Import ListNotations X64Words AguaL AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
 AguaLFrontStrCloseCode AguaLFrontStrCloseProgress AguaLFrontStrCloseValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseBounds.
Local Opaque word byte U W B UB add len8 eqb.
Lemma str_close_step_bounds m classes index value:
 U index<U(len8 m 243) ->strCloseStepModel m classes index=CloseDone value ->value<>W 0 ->
 U index<=U value<U(len8 m 243).
Proof.
 intros Inside Step Nonzero;unfold strCloseStepModel,strCloseTailModel in Step.
 pose proof(escape_scan_bounds m classes(len8 m 243)index ltac:(lia))as Bounds.
 remember(escapeScan m classes(len8 m 243)index)as cursor.
 destruct(U cursor<?U(len8 m 243))eqn:Before;[|discriminate];apply Z.ltb_lt in Before.
 destruct(eqb(strCloseByte m cursor)(W 34));[injection Step as <-;lia|].
 destruct(eqb(strCloseByte m cursor)(W 92));[|injection Step as <-;contradiction].
 destruct(U(add cursor(W 1))<?U(len8 m 243));[|injection Step as <-;contradiction].
 destruct(U(strCloseByte m(add cursor(W 1)))<?U(W 32));[injection Step as <-;contradiction|discriminate].
Qed.
Theorem str_close_model_bounds fuel m classes index value:
 strCloseModel fuel m classes index=Some value ->value<>W 0 ->U index<=U value<U(len8 m 243).
Proof.
 revert index;induction fuel as[|fuel IH];intros index Run Nonzero;[discriminate|].
 cbn[strCloseModel]in Run;destruct(U index<?U(len8 m 243))eqn:Before.
 2:{ injection Run as <-;contradiction. }
 apply Z.ltb_lt in Before;destruct(strCloseStepModel m classes index)as[result|next]eqn:Step.
 - injection Run as <-;eapply str_close_step_bounds;eassumption.
 - destruct(IH next Run Nonzero)as[First Last].
   destruct(str_close_step_progress m classes index next Before Step);lia.
Qed.
Theorem str_close_value_bounds m classes index:
 strCloseValue m classes index<>W 0 ->
 U index<=U(strCloseValue m classes index)<U(len8 m 243).
Proof.
 unfold strCloseValue;destruct(strCloseModel(Datatypes.S(List.length(bytes m 243)))m classes index)as[value|]eqn:Run;
 [intro Nonzero;eapply str_close_model_bounds;eassumption|contradiction].
Qed.
End AguaLFrontStrCloseBounds.
Print Assumptions AguaLFrontStrCloseBounds.str_close_value_bounds.
