(** The graph itself fixes the cost of each in-range singleton.
    Reusing an arbitrary witness for that cost might change its index.
    Keep the chosen index throughout the executable and semantic proofs. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadDecide.
From Front Require HeadDecision.
From Joint Require Import Arrows SeedTower ComposeData ComposeTable.
From Joint Require ComposePublic ComposeSwitch.
From Bridge Require CostTable.
From Count Require Generate Typed Realize.
From Live Require Install Uniform.
From Peel Require Family Admission.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition expense (gs:graph) := fold_right Nat.add 0 (map (@length nat) gs).

Lemma amount gs : size gs=length gs+expense gs.
Proof.
  unfold expense. induction gs as [|w gs ih];[reflexivity|].
  cbn [size length map fold_right]. lia.
Qed.

Lemma row gs j k : j<length gs ->
  pay (scores (repeat j k::gs)) [length gs]=S (k*pay (scores gs) [j]).
Proof.
  intros _. cbn [pay scores]. rewrite app_nth2.
  2: { rewrite scores_length;apply Nat.le_refl. } rewrite scores_length,Nat.sub_diag.
  cbn [nth]. rewrite !Nat.add_0_r. f_equal.
  induction k as [|k ih];[reflexivity|]. cbn [repeat Nat.mul pay]. now rewrite ih.
Qed.

Lemma width gs : valid gs -> Install.ready (expense gs) gs.
Proof.
  intro ok. split;[exact ok|]. clear ok.
  apply Forall_forall. intros w member. unfold expense.
  induction gs as [|u gs ih];[contradiction|]. cbn [map fold_right].
  destruct member as [->|tail];[lia|specialize (ih tail);lia].
Qed.

Theorem implement gs j : valid gs -> j<length gs ->
  exists ds,Family.instance gs j ds (pay (scores gs) [j]).
Proof.
  intros ok lt. pose proof (@width gs ok) as good.
  assert (vis:below (length gs) [j]) by (constructor;[exact lt|constructor]).
  destruct (@CostTable.public 3 _ _ (map index [j]) (Install.accept good))
    as (ds & r & hit & price).
  rewrite (Typed.word (Typed.entries gs ok) vis) in price.
  injection price as same <-.
  assert (len:length ds=pay (scores gs) [j]) by (symmetry;apply Nat2N.inj;exact same).
  exists ds. apply (@Family.transfer (expense gs)).
  split;[exact ok|]. split;[exact lt|]. split;[exact len|]. split;[reflexivity|]. split.
  - rewrite Realize.concrete,ComposePublic.public,ComposePublic.fixed.
    split;[exact ok|]. split;[exact vis|lia].
  - intro b. split;[now apply Uniform.width|]. split.
    + apply (@HeadDecision.local _ _ _ _ hit). intros n _. apply Typed.erase.
    + split;[now apply Typed.semantics|]. split.
      * intro f. rewrite Realize.concrete,ComposePublic.public. tauto.
      * split.
        -- intros mode f. exact (@ComposeSwitch.evaluate b gs [j] mode f ok vis).
        -- exact (@ComposeSwitch.separates b gs [j] ok vis).
Qed.

Theorem paid gs j ds d : Family.instance gs j ds d -> pay (scores gs) [j]=d.
Proof.
  intros (len & site & all). unfold Family.site in site.
  apply Admission.site in site as (ok & vis & _).
  destruct (@implement gs j ok (Forall_inv vis)) as (es & eq & _ & witness).
  pose proof (proj1 (all (leaf 0))) as hit.
  rewrite (proj1 (witness (leaf 0))) in hit. injection hit as <-. congruence.
Qed.

Print Assumptions amount.
Print Assumptions row.
Print Assumptions width.
Print Assumptions implement.
Print Assumptions paid.
