(** Source lawful table equality. Pointer-first entry equality has the same
    Boolean observation as exact structural equality; pointer identity adds
    no extra accepted pair. Arrays use their exact list contents. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality ExportRoundsRuns ExportRoundsPages ExportRoundsCounters.
Import ListNotations.
Unset Implicit Arguments.
Module ExportOwnerEquality.
Fixpoint array A(eq:A->A->bool)(xs ys:list A):bool:=match xs,ys with
 |[],[]=>true|x::xs,y::ys=>eq x y&&array A eq xs ys|_,_=>false end.
Theorem array_eq A eq:(forall x y,eq x y=true<->x=y)->forall xs ys,array A eq xs ys=true<->xs=ys.
Proof.
 intros Element xs;induction xs as[|x xs IH];intros[|y ys];cbn[array];try(split;[discriminate|intro E;discriminate]).
 - split;intro;reflexivity.
 - rewrite Bool.andb_true_iff,Element,IH;split;[intros[-> ->];reflexivity|intro E;inversion E;auto].
Qed.
Definition run a b:=(ExportRoundsRuns.first a=?ExportRoundsRuns.first b)&&
 (ExportRoundsRuns.ending a=?ExportRoundsRuns.ending b)&&(ExportRoundsRuns.rankStart a=?ExportRoundsRuns.rankStart b).
Theorem run_eq a b:run a b=true<->a=b.
Proof.
 destruct a,b;unfold run;cbn[ExportRoundsRuns.first ExportRoundsRuns.ending ExportRoundsRuns.rankStart];rewrite !Bool.andb_true_iff,!Nat.eqb_eq.
 split;[intros[[-> ->]->];reflexivity|intro E;inversion E;auto].
Qed.
Definition pages A eq(a b:ExportRoundsPages.Pages A):=
 array _ (array A eq)(ExportRoundsPages.pages a)(ExportRoundsPages.pages b)&&
 array _ run(ExportRoundsPages.runs a)(ExportRoundsPages.runs b)&&(ExportRoundsPages.count a=?ExportRoundsPages.count b).
Theorem pages_eq A eq:(forall x y,eq x y=true<->x=y)->forall a b,pages A eq a b=true<->a=b.
Proof.
 intros Element[ap ar an][bp br bn];unfold pages;cbn[ExportRoundsPages.pages ExportRoundsPages.runs ExportRoundsPages.count].
 rewrite !Bool.andb_true_iff,(array_eq _ _ (array_eq A eq Element)),(array_eq _ run run_eq),Nat.eqb_eq.
 split;[intros[[-> ->]->];reflexivity|intro E;inversion E;auto].
Qed.
Definition expr a b:=if expr_eq_dec a b then true else false.
Theorem expr_eq a b:expr a b=true<->a=b.
Proof. unfold expr;destruct(expr_eq_dec a b);intuition discriminate. Qed.
Definition prior a b:=pages Name Name_eqb(ExportRoundsPages.names a)(ExportRoundsPages.names b)&&
 pages Level Level_eqb(ExportRoundsPages.levels a)(ExportRoundsPages.levels b)&&
 pages Expr expr(ExportRoundsPages.expressions a)(ExportRoundsPages.expressions b).
Theorem prior_eq a b:prior a b=true<->a=b.
Proof.
 destruct a,b;unfold prior;cbn[ExportRoundsPages.names ExportRoundsPages.levels ExportRoundsPages.expressions].
 rewrite !Bool.andb_true_iff,(pages_eq Name Name_eqb Name_eqb_eq),(pages_eq Level Level_eqb Level_eqb_eq),(pages_eq Expr expr expr_eq).
 split;[intros[[-> ->]->];reflexivity|intro E;inversion E;auto].
Qed.
Definition current P c0 P' c0':=ExportRoundsCounters.beq c0 c0'&&prior P P'.
Theorem current_eq P c0 P' c0':current P c0 P' c0'=true<->c0=c0'/\P=P'.
Proof. unfold current;rewrite Bool.andb_true_iff,ExportRoundsCounters.beq_iff,prior_eq;reflexivity. Qed.
End ExportOwnerEquality.
Print Assumptions ExportOwnerEquality.current_eq.
