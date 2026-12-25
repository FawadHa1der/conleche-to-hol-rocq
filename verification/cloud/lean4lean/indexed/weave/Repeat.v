(** The number of declarations and the query spine are both fixed.
    A duplicated formal can nevertheless exceed any round budget. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require PolicyCore BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Live Require Twins.
From Least Require Domain.
From Weave Require Pending Pair Dispatch Iter.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition open_at k x := core_apps (Domain.value b Iter.pass) [x;Iter.nest k x].
Definition table k := Pair.rows b op b Iter.pass (Iter.top k).

Section Walk.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (x:expr).
Hypothesis hit:find_decl Twins.z env=
  Some (entry exposed Twins.z [] (paint (arr b op)) (Domain.value b Iter.pass)).
Local Abbreviation go := (step mode env ps g).

Lemma skip k f :
  whnf_core_step (checker_mode mode f env ps) f env ps false g (open_at k x)=
  PolicyCore.local mode f env ps g (Iter.nest k x).
Proof.
  exact (@PolicyCore.apply_batch mode env ps g NameAnon BDefault (paint b) (body Iter.pass) x [Iter.nest k x] f).
Qed.

Lemma more k f : go (S (S f)) (open_at (S k) x)=Accept (WhnfContinue (open_at k x)).
Proof.
  assert (run:whnf_core_step (checker_mode mode (S (S f)) env ps)
      (S (S f)) env ps false g (open_at (S k) x)=
      Accept (core_apps (EConst Twins.z []) [x;Iter.nest k x])).
  { rewrite skip. exact (@Pending.rebuilt mode env ps g Twins.z Twins.z (paint (arr b op))
      HintOpaque (Domain.value b Iter.pass) f x [Iter.nest k x] hit). }
  now rewrite (@Pending.finish mode env ps g Twins.z Twins.z (paint (arr b op))
    HintOpaque (Domain.value b Iter.pass) _ _ _ _ hit run).
Qed.

Lemma tail k m f :
  run_whnf_rounds m (go (S (S f))) (open_at k x)=
    if S k<=?m then Accept (body id) else Decline OutOfFuel.
Proof.
  induction k as [|k ih] in m|-*;destruct m as [|m];try reflexivity.
  - cbn [run_whnf_rounds]. rewrite more. exact (ih m).
Qed.
End Walk.

Section Program.
Variables (k:nat) (mode:reduction_mode) (ps:list name) (g:context).
Local Abbreviation env:=(table k).

Lemma choose f x :
  Dispatch.decision b Iter.pass 0 (body (Iter.top k)) f x=
  if 2<=?f then Accept (WhnfContinue (open_at k x)) else Decline OutOfFuel.
Proof.
  unfold Iter.top. rewrite Iter.spine,Dispatch.neutral.
  unfold open_at. rewrite <-Iter.plug. reflexivity.
Qed.

Theorem rounds f m x :
  run_whnf_rounds m (step mode env ps g (Nat.pred f)) (call Twins.c (call Twins.z x))=
  if (k+3<=?m) && (3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  pose proof (Pair.installed b op b Iter.pass (Iter.top k)) as hit.
  rewrite (@Dispatch.rounds b op b Iter.pass (Iter.top k) env mode ps g hit m f 0 _ x
    (Iter.trace k) (Iter.scope k)).
  unfold Dispatch.dispatch.
  destruct m as [|[|m]].
  - rewrite (proj2 (Nat.leb_gt (k+3) 0) ltac:(lia)). now destruct (2<=?f).
  - rewrite (proj2 (Nat.leb_gt (k+3) 1) ltac:(lia)). now destruct (2<=?f).
  - rewrite choose. destruct f as [|[|[|f]]];cbn [Nat.leb];try now rewrite andb_false_r.
    cbn [bind Nat.pred]. rewrite (@tail mode env ps g x (proj1 hit) k m f).
  rewrite andb_true_r. replace (k+3) with (S (S (S k))) by lia. reflexivity.
Qed.

Theorem method f p :
  whnf_method (checker_mode mode f env ps) g (Pair.query p)=
  if (k+3<=?whnf_round_limit mode) && (3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  destruct f;[now rewrite andb_false_r|]. exact (rounds (S f) (whnf_round_limit mode) (body p)).
Qed.

End Program.

Theorem public k ps g f p :
  whnf f (table k) ps g (Pair.query p)=
  if (k+3<=?whnf_round_limit NormalReduction) && (3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite <-(@method k NormalReduction ps g f p).
  destruct f as [|f];[reflexivity|]. change (Pair.query p) with (wrap [Twins.c;Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Print Assumptions skip.
Print Assumptions more.
Print Assumptions tail.
Print Assumptions choose.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
