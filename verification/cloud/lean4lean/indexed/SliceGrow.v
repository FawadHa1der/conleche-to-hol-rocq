(** Recover a dictionary-independent criterion on actual first-visible
    declarations. Positions are only needed when going back to graphs. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import SliceNames AutoPriorOrder.

(** One sweep never removes a key. All visible forwarders whose
    children are already available can be added, even if the table
    order is adversarial. Unreadable and cyclic rows can be skipped. *)
Section Build.
Variables (a:Arrows.tree) (env:environment).

Definition push p n :=
  match PickRead.accept (p++[n]) a env with Some _=>p++[n] | None=>p end.

Lemma advance p n : readable p a env ->
  readable (push p n) a env /\ incl p (push p n) /\
    (row a env n p -> In n (push p n)).
Proof.
  intro ok. unfold push.
  destruct (PickRead.accept _ _ _) as [gs|] eqn:e.
  - split;[now exists gs|]. split;[apply incl_appl,incl_refl|].
    intros. apply in_or_app;right;now left.
  - split;[assumption|]. split;[apply incl_refl|].
    intro seen. destruct (in_dec equal n p);[assumption|].
    destruct (proj2 (@snoc p a env n) (conj ok (conj n0 seen))) as [w hit]. congruence.
Qed.

Fixpoint sweep p ns :=
  match ns with []=>p | n::xs=>sweep (push p n) xs end.

Lemma weaken p q n : incl p q -> row a env n p -> row a env n q.
Proof. intros sub (xs & use & found). exists xs. split;[eapply incl_tran;eassumption|assumption]. Qed.

Lemma scan ns p : readable p a env ->
  readable (sweep p ns) a env /\ incl p (sweep p ns) /\
  forall n,In n ns -> row a env n p -> In n (sweep p ns).
Proof.
  revert p. induction ns as [|x xs ih];intros p ok;cbn [sweep].
  - split;[assumption|]. split;[apply incl_refl|intros n []].
  - destruct (@advance p x ok) as (done & sub & add).
    destruct (ih _ done) as (ready & more & take).
    split;[assumption|]. split;[eapply incl_tran;eassumption|].
    intros n [<-|mem] seen;[now apply more,add|].
    apply take;[assumption|]. eapply weaken;eassumption.
Qed.

Fixpoint grow fuel :=
  match fuel with 0=>[] | S k=>sweep (grow k) (keys env) end.

Lemma safe k : readable (grow k) a env.
Proof. induction k;[apply empty|exact (proj1 (@scan (keys env) _ IHk))]. Qed.

Lemma covers ns : readable ns a env ->
  forall k,length ns<=k -> incl ns (grow k).
Proof.
  induction ns as [|n ns ih] using rev_ind.
  - intros _ k _ x [].
  - rewrite snoc. intros (ok & _ & deps) [|k] len;rewrite length_app in len;cbn [length] in len;[lia|].
    specialize (ih ok k ltac:(lia)).
    destruct (@scan (keys env) (grow k) (safe k)) as (_ & sub & take).
    intros x mem. apply in_app_or in mem as [m|[<-|[]]];[apply sub,ih;assumption|].
    apply take.
    + destruct deps as [refs [_ hit]]. exact (present hit).
    + eapply weaken;eassumption.
Qed.

Definition maximal := grow (length (keys env)).
Theorem largest ns : readable ns a env -> incl ns maximal.
Proof.
  intros [gs ok]. apply covers;[now exists gs|]. exact (proj2 (proj2 (bound ok))).
Qed.
End Build.

Print Assumptions advance.
Print Assumptions weaken.
Print Assumptions scan.
Print Assumptions safe.
Print Assumptions covers.
Print Assumptions largest.
