From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import SliceNames SliceRaw SliceDemand AutoPriorOrder.
From Joint Require SliceGrow.

(** Read the selected order backwards. Once a row is needed, its
    entire body is earlier in the order. A skipped row can never
    be requested later by this scan. Demand is a list with possible
    repetitions, so delete all occurrences of a discharged name. *)
Section Prune.
Variable env:environment.

Fixpoint prune (later wanted:list name) :=
  match later with
  | []=>[]
  | x::xs=>if in_dec equal x wanted
    then prune xs (remove equal x wanted++deps env x)++[x]
    else prune xs wanted
  end.

Definition least wanted p :=
  incl wanted p /\ forall q, closed env q -> incl wanted q -> incl p q.

Lemma complete a p : readable p a env -> forall wanted,incl wanted p ->
  let picked:=prune (rev p) wanted in
  readable picked a env /\ incl picked p /\ least wanted picked.
Proof.
  induction p as [|n p ih] using rev_ind.
  - intros ok wanted sub. split;[assumption|]. split;[apply incl_refl|].
    split;[assumption|intros q _ _ x []].
  - rewrite snoc. intros (old & fresh & found) wanted sub.
    cbv zeta. rewrite rev_app_distr. cbn [rev List.app prune].
    destruct (in_dec equal n wanted) as [yes|no].
    + destruct (children found) as [seen earlier].
      set (ask:=remove equal n wanted++deps env n).
      assert (all:incl ask p).
      { unfold ask. apply incl_app;[|assumption]. intros x h.
        apply in_remove in h as [m ne]. specialize (sub _ m). apply in_app_or in sub as [hit|[<-|[]]];
          [assumption|contradiction]. }
      destruct (ih old ask all) as (ok & small & need & few).
      split.
      * apply snoc. split;[assumption|]. split;[auto|].
        exists (deps env n). split;[|assumption].
        intros x h. apply need. apply in_or_app. now right.
      * split.
        -- apply incl_app;[now apply incl_appl|apply incl_appr,incl_refl].
        -- split.
           ++ intros x hit. apply in_or_app. destruct (equal x n) as [->|ne];[right;now left|].
              left. apply need. apply in_or_app. left. now apply in_in_remove.
           ++ intros q shut allq. apply incl_app.
              ** apply few;[assumption|]. apply incl_app.
                 --- intros x m. apply in_remove in m as [m _]. auto.
                 --- apply shut,allq;assumption.
              ** intros x [<-|[]]. auto.
    + assert (all:incl wanted p).
      { intros x m. specialize (sub _ m). apply in_app_or in sub as [prev|[<-|[]]];tauto. }
      destruct (ih old wanted all) as (ok & small & minimal).
      split;[assumption|]. split;[now apply incl_appl|assumption].
Qed.
End Prune.

Definition prior a env rs := prune env (rev (SliceGrow.maximal a env)) (needed rs).

Theorem extract p a env rs : AppendPickBatch.grammar p a env rs ->
  AppendPickBatch.grammar (prior a env rs) a env rs /\
  least env (needed rs) (prior a env rs).
Proof.
  intro form. pose proof (needs form) as required.
  pose proof (proj1 (raw p a env rs) form) as [old _].
  assert (sub:incl (needed rs) (SliceGrow.maximal a env)).
  { eapply incl_tran;[exact required|now apply SliceGrow.largest]. }
  destruct (@complete env a _ (SliceGrow.safe _ _ _) _ sub) as (ok & _ & min).
  split;[|assumption]. exact (@SliceDemand.replace p _ a env rs form ok (proj1 min)).
Qed.

Print Assumptions complete.
Print Assumptions extract.
