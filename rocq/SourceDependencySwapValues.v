(** Exact readback after the bounded vector swaps used by qpartition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencySortSwap ExportRoundsSet.
Unset Implicit Arguments.
Module SourceDependencySwapValues.
Module S:=SourceDependencySortSwap.
Theorem value A(xs:list A)i j k default:i<length xs->j<length xs->
 nth k(S.swap A xs i j)default=
 if k=?j then nth i xs default else if k=?i then nth j xs default else nth k xs default.
Proof.
 intros I J;unfold S.swap.
 destruct(nth_error xs i)as[x|]eqn:AtI;[|apply nth_error_None in AtI;lia].
 destruct(nth_error xs j)as[y|]eqn:AtJ;[|apply nth_error_None in AtJ;lia].
 apply nth_error_nth with(d:=default)in AtI;apply nth_error_nth with(d:=default)in AtJ.
 rewrite !ExportRoundsSet.nth_value,ExportRoundsSet.size.
 assert(IB:(i<?length xs)=true)by(apply Nat.ltb_lt;exact I).
 assert(JB:(j<?length xs)=true)by(apply Nat.ltb_lt;exact J).
 rewrite IB,JB,!andb_true_r,AtI,AtJ;reflexivity.
Qed.
End SourceDependencySwapValues.
Print Assumptions SourceDependencySwapValues.value.
