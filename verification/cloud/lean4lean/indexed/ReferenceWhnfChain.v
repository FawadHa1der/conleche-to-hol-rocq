(** A nested global identity costs one round per occurrence but
    constant checker depth. After the first unfold the next round
    contracts beta and unfolds the next reference in one pass. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require ReferenceWhnf.
Fixpoint nest n b d :=
  match d with
  | 0=>body (ident b)
  | S j=>EApp (EConst n []) (nest n b j)
  end.

Lemma support env n b d : core_supported env (nest n b d)=true.
Proof. induction d;[apply BottomSelf.support|exact IHd]. Qed.

Lemma hook n b d : core_reduce_native (EApp (EConst n []) (nest n b d))=Accept None.
Proof. destruct d;reflexivity. Qed.

Section Active.
Variable env:environment.
Variable n:name.
Variable s:style.
Variable a b:Arrows.tree.
Variable ps:list name.
Variable g:context.
Hypothesis hit : find_decl n env=Some (ReferenceWhnf.stored s n a).
Hypothesis active : ReferenceWhnf.opens s=true.

Definition red d:=EApp (body (ident a)) (nest n b d).
Definition step mode f:=whnf_round_step (checker_mode mode f env ps) f env ps g.

Lemma first mode f d :
  step mode (S f) (nest n b (S d))=Accept (WhnfContinue (red d)).
Proof.
  pose proof (@ReferenceWhnf.call env n s a hit mode f ps g _ (hook n b d)) as go.
  rewrite active in go. exact go.
Qed.

Lemma next mode f d :
  step mode (S (S f)) (red (S d))=Accept (WhnfContinue (red d)).
Proof.
  pose proof (first mode (S f) d) as go. unfold step,whnf_round_step in go |- *.
  change (whnf_core_step _ _ _ _ _ _ (red (S d))) with
    (whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g
      (EApp (EConst n []) (nest n b d))).
  cbn [nest] in go.
  rewrite (@ReferenceWhnf.rebuilt env n s a hit mode f ps false g _).
  rewrite (@ReferenceWhnf.rebuilt env n s a hit mode (S f) ps false g _) in go.
  exact go.
Qed.

Lemma loop mode f d m :
  run_whnf_rounds m (step mode (S (S f))) (red d)=
  if S d<=?m then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  revert m. induction d as [|d ih];intros [|m];try reflexivity.
  cbn [run_whnf_rounds]. rewrite next. exact (ih m).
Qed.

Definition need d:=Nat.min 2 d.

Theorem budget mode f d m :
  run_whnf_rounds m (step mode f) (nest n b d)=
    if (need d<=?f) && (S d<=?m)
    then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  destruct d as [|d].
  - destruct m;reflexivity.
  - destruct f as [|f].
    + destruct m;reflexivity.
    + destruct m as [|m];[now rewrite andb_false_r|].
      cbn [run_whnf_rounds]. rewrite first. cbn [Syntax.bind].
      destruct f as [|f].
      * destruct d,m;reflexivity.
      * rewrite loop. destruct d;reflexivity.
Qed.

Theorem method mode f d :
  whnf_method (checker_mode mode f env ps) g (nest n b d)=
    if (S (need d)<=?f) && (S d<=?whnf_round_limit mode)
    then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|]. exact (budget mode f d (whnf_round_limit mode)).
Qed.

Theorem public f d :
  whnf f env ps g (nest n b d)=
    if (S (need d)<=?f) && (S d<=?normal_whnf_rounds)
    then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|]. unfold whnf. rewrite support.
  exact (method NormalReduction (S f) d).
Qed.

Theorem success f d :
  (exists y, whnf f env ps g (nest n b d)=Accept y) <->
  S (need d)<=f /\ d<normal_whnf_rounds.
Proof.
  rewrite public. set (r:=normal_whnf_rounds).
  rewrite <-Nat.leb_le. change (d<r) with (S d<=r).
  rewrite <-Nat.leb_le,<-andb_true_iff. destruct (_ && _);[split;[auto|intros;now eexists]|].
  split;[intros [y bad]|];discriminate.
Qed.

Theorem blocked d : normal_whnf_rounds<=d ->
  forall f, whnf f env ps g (nest n b d)=Decline OutOfFuel.
Proof.
  intros tall f. rewrite public,(proj2 (Nat.leb_gt (S d) _) (proj2 (Nat.lt_succ_r _ _) tall)),andb_false_r.
  reflexivity.
Qed.
End Active.

Print Assumptions first.
Print Assumptions next.
Print Assumptions loop.
Print Assumptions budget.
Print Assumptions method.
Print Assumptions public.
Print Assumptions success.
Print Assumptions blocked.
