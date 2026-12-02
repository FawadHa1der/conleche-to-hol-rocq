(** The concrete-handle traversal only extends visited keys and collected
    references, and its finite run relation has a unique result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLHoistHandleModel.
Import ListNotations X64Words AguaLArenaExprGraph AguaLHoistHandleModel.
Unset Implicit Arguments.
Module AguaLHoistHandleFacts.
Theorem monotone names graph:
 (forall seen accumulated key finalSeen finalNames,Run names graph seen accumulated key finalSeen finalNames->
   incl seen finalSeen/\incl accumulated finalNames)/\
 (forall seen accumulated keys finalSeen finalNames,Runs names graph seen accumulated keys finalSeen finalNames->
   incl seen finalSeen/\incl accumulated finalNames).
Proof.
 apply mutual_induction.
 - intros seen accumulated key Member;split;apply incl_refl.
 - intros seen accumulated key node added finalSeen finalNames Missing View Direct Children[Seen Names];split.
   + intros old Member;apply Seen;right;exact Member.
   + intros name Member;apply Names;apply in_or_app;left;exact Member.
 - intros seen accumulated;split;apply incl_refl.
 - intros seen accumulated key rest middleSeen middleNames finalSeen finalNames First[SeenFirst NamesFirst]Rest[SeenRest NamesRest].
   split;[eapply incl_tran;[exact SeenFirst|exact SeenRest]|eapply incl_tran;[exact NamesFirst|exact NamesRest]].
Qed.
Theorem deterministic names graph:
 (forall seen accumulated key finalSeen finalNames,Run names graph seen accumulated key finalSeen finalNames->
   forall otherSeen otherNames,Run names graph seen accumulated key otherSeen otherNames->finalSeen=otherSeen/\finalNames=otherNames)/\
 (forall seen accumulated keys finalSeen finalNames,Runs names graph seen accumulated keys finalSeen finalNames->
   forall otherSeen otherNames,Runs names graph seen accumulated keys otherSeen otherNames->finalSeen=otherSeen/\finalNames=otherNames).
Proof.
 apply mutual_induction.
 - intros seen accumulated key Member otherSeen otherNames Other;inversion Other;subst;try contradiction;split;reflexivity.
 - intros seen accumulated key node added finalSeen finalNames Missing View Direct Children IH otherSeen otherNames Other.
   inversion Other as[seen' accumulated' key' Member|seen' accumulated' key' node' added' finalSeen' finalNames' Missing' View' Direct' Children'];subst;[contradiction|].
   rewrite View in View';injection View' as Node;subst node';rewrite Direct in Direct';injection Direct' as Added;subst added'.
   apply IH;exact Children'.
 - intros seen accumulated otherSeen otherNames Other;inversion Other;subst;split;reflexivity.
 - intros seen accumulated key rest middleSeen middleNames finalSeen finalNames First IHFirst Rest IHRest otherSeen otherNames Other.
   inversion Other as[|seen' accumulated' key' rest' middleSeen' middleNames' finalSeen' finalNames' First' Rest'];subst.
   destruct(IHFirst _ _ First')as[Seen Names];subst middleSeen' middleNames';apply IHRest;exact Rest'.
Qed.
End AguaLHoistHandleFacts.
Print Assumptions AguaLHoistHandleFacts.deterministic.
