(** Source-level zero facts used by the actual comparison proof. These
    lemmas connect concrete distribution and parameter case splits to
    the exact source zero-equivalence acceptance criterion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From ConLeche Require Import Syntax LevelCompare AguaLLevelSubstContract.
Import ListNotations Syntax AguaLLevelSubstContract.
Unset Implicit Arguments.
Module AguaLLevelZeroSemantics.
Definition LevelZero value:=forall phi:Name->nat,Level_eval phi value=0.
Lemma level_zero_simplified value:LevelZero(Level_simplify value)<->LevelZero value.
Proof. unfold LevelZero;split;intros H phi;specialize(H phi);rewrite Level_eval_simplify in *;exact H. Qed.
Lemma level_zero_characterization value:LevelZero value<->Level_simplify value=LZero.
Proof.
 split.
 - intro H;apply UniverseCompare.simplify_zero_iff;exact(H(fun _=>1)).
 - intros H phi;rewrite <-Level_eval_simplify,H;reflexivity.
Qed.
Lemma level_zero_nested a x y:
 LevelZero(LMax(LIMax a y)(LIMax x y))->LevelZero(LIMax a(LIMax x y)).
Proof. intros H phi;specialize(H phi);cbn[Level_eval]in *;rewrite UniverseCompare.imax_nested;exact H. Qed.
Lemma level_zero_distribution a x y:
 LevelZero(Level_simplify(LMax(LIMax a x)(LIMax a y)))->LevelZero(LIMax a(LMax x y)).
Proof.
 intro H;pose proof(proj1(level_zero_simplified(LMax(LIMax a x)(LIMax a y)))H)as Zero;intros phi;specialize(Zero phi).
 cbn[Level_eval]in *;rewrite UniverseCompare.imax_distrib;exact Zero.
Qed.
Lemma level_zero_cases name value:
 LevelZero(Level_simplify(sourceSubst name LZero value))->
 LevelZero(Level_simplify(sourceSubst name(LSucc(LParam name))value))->LevelZero value.
Proof.
 intros Zero Succ phi;destruct(phi name)as[|k]eqn:Value.
 - specialize(Zero phi);unfold sourceSubst in Zero.
   rewrite UniverseCompare.subst_zero_eval in Zero by exact Value;exact Zero.
 - specialize(Succ(UniverseCompare.override phi name k));unfold sourceSubst in Succ.
   rewrite UniverseCompare.subst_succ_eval in Succ by exact Value;exact Succ.
Qed.
End AguaLLevelZeroSemantics.
Print Assumptions AguaLLevelZeroSemantics.level_zero_cases.
