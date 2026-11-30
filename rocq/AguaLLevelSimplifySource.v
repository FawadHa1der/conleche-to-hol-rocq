(** Constructor-directed imax simplification is exactly the source rule;
    its zero/one shortcuts match the two nested original node reads. *)
From ConLeche Require Import Syntax.
Unset Implicit Arguments.
Module AguaLLevelSimplifySource.
Definition rightIMax a b:=match b with Syntax.LZero=>Syntax.LZero|Syntax.LSucc _=>Syntax.Level_combining a b|_=>Syntax.LIMax a b end.
Definition combineIMax a b:=match a with
 |Syntax.LZero|Syntax.LSucc Syntax.LZero=>b
 |_=>rightIMax a b end.
Theorem source_simplify_imax a b:
 Syntax.Level_simplify(Syntax.LIMax a b)=combineIMax(Syntax.Level_simplify a)(Syntax.Level_simplify b).
Proof.
 cbn[Syntax.Level_simplify];remember(Syntax.Level_simplify a)as left;remember(Syntax.Level_simplify b)as right.
 destruct left;try reflexivity;destruct left;reflexivity.
Qed.
End AguaLLevelSimplifySource.
Print Assumptions AguaLLevelSimplifySource.source_simplify_imax.
