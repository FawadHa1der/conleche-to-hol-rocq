(** Defined expression meaning is monotone in its explicit leaf readers.
    This permits choosing a common sufficient concrete name/level fuel for
    every old source expression and a newly read level. *)
From ConLeche Require Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation.
Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation.
Unset Implicit Arguments.
Module AguaLArenaExprReaderExtension.
Theorem expr_denotes_readers N L names names' levels levels' lists lists' graph h tree:
 (forall h value,names h=Some value->names' h=Some value)->
 (forall h value,levels h=Some value->levels' h=Some value)->
 (forall h value,lists h=Some value->lists' h=Some value)->
 ExprDenotes N L names levels lists graph h tree->ExprDenotes N L names' levels' lists' graph h tree.
Proof.
 intros Names Levels Lists Meaning;induction Meaning.
 - apply denotes_bvar;exact H.
 - eapply denotes_fvar;[exact H|exact IHMeaning].
 - eapply denotes_sort;[exact H|apply Levels;exact H0].
 - eapply denotes_const;[exact H|apply Names;exact H0|apply Lists;exact H1].
 - eapply denotes_app;[exact H|exact IHMeaning1|exact IHMeaning2].
 - eapply denotes_lam;[exact H|exact IHMeaning1|exact IHMeaning2].
 - eapply denotes_forall;[exact H|exact IHMeaning1|exact IHMeaning2].
 - eapply denotes_let;[exact H|exact IHMeaning1|exact IHMeaning2|exact IHMeaning3].
 - apply denotes_lit;exact H.
 - eapply denotes_proj;[exact H|apply Names;exact H0|exact IHMeaning].
Qed.
End AguaLArenaExprReaderExtension.
Print Assumptions AguaLArenaExprReaderExtension.expr_denotes_readers.
