(** Every continued iteration of the actual closing-quote scanner advances
    within the represented byte-array endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeRun
 AguaLFrontEscapeRunFacts AguaLFrontStrCloseCode.
Import ListNotations X64Words AguaL AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontStrCloseCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseProgress.
Local Opaque word byte U W B UB add len8 eqb.
Lemma str_close_add_one index ending : U index<U ending -> U(add index(W 1))=U index+1.
Proof.
 intro Inside;rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small.
 pose proof(U_range index);pose proof(U_range ending);lia.
Qed.
Lemma str_close_add_two index ending :
 U index<U ending -> U(add index(W 1))<U ending -> U(add index(W 2))=U index+2.
Proof.
 intros Inside Ahead;rewrite(str_close_add_one index ending Inside)in Ahead.
 rewrite add_unsigned;change(U(W 2))with 2;apply Z.mod_small.
 pose proof(U_range index);pose proof(U_range ending);lia.
Qed.
Theorem str_close_step_progress m classes index next :
 U index<U(len8 m 243) -> strCloseStepModel m classes index=CloseNext next ->
 U index<U next /\ U next<=U(len8 m 243).
Proof.
 intros Inside Step;unfold strCloseStepModel in Step.
 pose proof(escape_scan_bounds m classes(len8 m 243)index ltac:(lia))as Bounds.
 remember(escapeScan m classes(len8 m 243)index)as cursor eqn:At.
 unfold strCloseTailModel in Step.
 destruct(U cursor<?U(len8 m 243))eqn:Within.
 - apply Z.ltb_lt in Within.
   destruct(eqb(strCloseByte m cursor)(W 34));[discriminate|].
   destruct(eqb(strCloseByte m cursor)(W 92));[|discriminate].
   destruct(U(add cursor(W 1))<?U(len8 m 243))eqn:Ahead;[|discriminate].
   destruct(U(strCloseByte m(add cursor(W 1)))<?U(W 32));[discriminate|].
   injection Step as Next;subst next;apply Z.ltb_lt in Ahead.
   rewrite(str_close_add_two cursor(len8 m 243)Within Ahead).
   rewrite(str_close_add_one cursor(len8 m 243)Within)in Ahead;lia.
 - apply Z.ltb_ge in Within;injection Step as Next;subst next;lia.
Qed.
End AguaLFrontStrCloseProgress.
Print Assumptions AguaLFrontStrCloseProgress.str_close_step_progress.
