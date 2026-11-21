(** The source's sorted-array fold compares only the last output entry
    and appends when different. Its list implementation is exactly a
    previous-value scan, preserving membership even before sortedness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDependencyDedup.
Definition back(xs:list nat):=nth_error xs(length xs-1).
Definition same(prev:option nat)x:=match prev with None=>false|Some value=>value=?x end.
Definition step acc x:=if same(back acc)x then acc else acc++[x].
Definition run xs:=fold_left step xs[].
Fixpoint squeeze prev xs:=match xs with
 |[]=>[]|x::rest=>if same prev x then squeeze prev rest else x::squeeze(Some x)rest end.
Lemma back_push acc x:back(acc++[x])=Some x.
Proof.
 unfold back;rewrite length_app;cbn[length];replace(length acc+1-1)with(length acc)by lia.
 rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
Qed.
Theorem fold_exact xs:forall acc,fold_left step xs acc=acc++squeeze(back acc)xs.
Proof.
 induction xs as[|x rest IH];intro acc;[cbn[fold_left squeeze];rewrite app_nil_r;reflexivity|].
 cbn[fold_left squeeze];rewrite IH;unfold step;destruct(same(back acc)x);[reflexivity|].
 rewrite back_push,<-app_assoc;reflexivity.
Qed.
Theorem exact xs:run xs=squeeze None xs.
Proof. apply fold_exact. Qed.
Lemma membership xs:forall prev value,
 (In value(squeeze prev xs) \/ prev=Some value)<->(In value xs \/ prev=Some value).
Proof.
 induction xs as[|x rest IH];intros prev value;[cbn[squeeze In];tauto|].
 cbn[squeeze];destruct prev as[p|];cbn[same].
 - destruct(p=?x)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst p;rewrite IH;cbn[In];intuition congruence.
   + pose proof(IH(Some x)value)as Tail;cbn[In];intuition congruence.
 - pose proof(IH(Some x)value)as Tail;cbn[In];intuition congruence.
Qed.
Theorem members xs value:In value(run xs)<->In value xs.
Proof. rewrite exact;pose proof(membership xs None value);intuition discriminate. Qed.
End SourceInstallDependencyDedup.
Print Assumptions SourceInstallDependencyDedup.exact.
Print Assumptions SourceInstallDependencyDedup.members.
