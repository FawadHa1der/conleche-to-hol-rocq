(** Exact source run append/fusion, preserving every index's assigned rank. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportFindSome ExportRoundsRuns ExportRoundsRank.
Import ListNotations ExportRoundsRuns.
Unset Implicit Arguments.
Module ExportRoundsPushRun.
Definition back(rs:list Run):=match rev rs with[]=>None|r::_=>Some r end.
Definition pop(rs:list Run):=rev(tl(rev rs)).
Definition continues y x:=(ending y=?first x)&&(rankStart y+(ending y-first y)=?rankStart x).
Definition fused y x:=mkRun(first y)(ending x)(rankStart y).
Definition pushRun rs x:=match back rs with
 |None=>rs++[x]|Some y=>if continues y x then pop rs++[fused y x]else rs++[x]end.
Definition orElse A(lhs rhs:option A):=match lhs with Some value=>Some value|None=>rhs end.
Lemma back_snoc rs x:back(rs++[x])=Some x.
Proof. unfold back;rewrite rev_app_distr;reflexivity. Qed.
Lemma pop_snoc rs x:pop(rs++[x])=rs.
Proof. unfold pop;rewrite rev_app_distr;cbn[rev app tl];apply rev_involutive. Qed.
Lemma push_snoc rs y x:pushRun(rs++[y])x=
 if continues y x then rs++[fused y x]else(rs++[y])++[x].
Proof. unfold pushRun;rewrite back_snoc,pop_snoc;reflexivity. Qed.
Theorem rank_fuse y x j:ending y=first x->rankStart y+(ending y-first y)=rankStart x->
 first y<=ending y->first x<=ending x->rank(fused y x)j=orElse _ (rank y j)(rank x j).
Proof.
 intros Join Offset Y X;unfold rank,fused;cbn[first ending rankStart].
 repeat match goal with|-context[?b&&?c]=>destruct b eqn:?;destruct c eqn:?;cbn[andb]end;
 repeat match goal with|-context[if ?b then _ else _]=>destruct b eqn:? end;
 unfold orElse;
 repeat match goal with
 |H:(_<=? _)=true|-_=>apply Nat.leb_le in H
 |H:(_<=? _)=false|-_=>apply Nat.leb_gt in H
 |H:(_<? _)=true|-_=>apply Nat.ltb_lt in H
 |H:(_<? _)=false|-_=>apply Nat.ltb_ge in H end;
 try reflexivity;try(f_equal;lia);exfalso;lia.
Qed.
Lemma find_snoc rs x j:ExportRoundsRank.findRank(rs++[x])j=
 orElse _ (ExportRoundsRank.findRank rs j)(rank x j).
Proof.
 unfold ExportRoundsRank.findRank;rewrite ExportFindSome.append;cbn[ExportFindSome.find].
 destruct(ExportFindSome.find _ _ (fun r=>rank r j)rs), (rank x j);reflexivity.
Qed.
Theorem find rs x j:Forall(fun r=>first r<=ending r)rs->first x<=ending x->
 ExportRoundsRank.findRank(pushRun rs x)j=orElse _ (ExportRoundsRank.findRank rs j)(rank x j).
Proof.
 induction rs using rev_ind;intros All X.
 - cbn[pushRun back rev app ExportRoundsRank.findRank ExportFindSome.find orElse];destruct(rank x j);reflexivity.
 - rewrite push_snoc;destruct(continues x0 x)eqn:Merge.
   + unfold continues in Merge;apply Bool.andb_true_iff in Merge as[Join Offset];apply Nat.eqb_eq in Join,Offset.
     rewrite Forall_app in All;destruct All as[Earlier Last];inversion Last;subst.
     rewrite !find_snoc,rank_fuse by assumption.
     destruct(ExportRoundsRank.findRank rs j);reflexivity.
   + apply find_snoc.
Qed.
End ExportRoundsPushRun.
Print Assumptions ExportRoundsPushRun.rank_fuse.
Print Assumptions ExportRoundsPushRun.find.
