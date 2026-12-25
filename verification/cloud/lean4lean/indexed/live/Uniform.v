(** Simultaneous realization on closed identity programs with an
    arbitrary arity cap. The same graph supports every selected cost
    at every arrow tree. Only the selected register and trace may
    depend on which cost was requested. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadDecide.
From Front Require HeadDecision.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposeAdmit ComposePublic ComposeSwitch.
From Bridge Require Chronology Double CostTable.
From Count Require Generate Typed Realize.
From Live Require Import Gates.
From Live Require Install Needed.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition instance k gs j ds d :=
  valid gs /\ j<length gs /\ length ds=d /\ pay (scores gs) [j]=d /\
  Realize.admitted (leaf 0) gs j 2 /\
  forall b,
    Double.arity (table (D b) gs) k /\
    decide (table (D b) gs) [index j]=Some (ds,[]) /\
    Typed.certified_trace b gs [j] d /\
    (forall f,Realize.admitted b gs j f <-> ComposePublic.charge b gs [j]<=f) /\
    Realize.execution b gs j d.

Definition uniformly k n (targets:nat->Prop) :=
  exists gs,length gs=n /\
    check_declarations 2 [] (inputs (D (leaf 0)) gs)=Accept (table (D (leaf 0)) gs) /\
    Double.arity (table (D (leaf 0)) gs) k /\
    forall d,targets d -> exists j ds,instance k gs j ds d.

Lemma positive k gs j ds d : instance k gs j ds d -> 0<d.
Proof.
  intros (_ & lt & _ & <- & _). cbn [pay]. rewrite Nat.add_0_r.
  induction gs as [|w gs ih];[inversion lt|]. cbn [scores]. cbn [length] in lt.
  destruct (Nat.eq_dec j (length gs)) as [->|neq].
  - rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
    cbn [nth]. lia.
  - rewrite app_nth1 by (rewrite scores_length;lia). apply ih. lia.
Qed.

Lemma width k gs a : Install.ready k gs -> Double.arity (table a gs) k.
Proof. intros good n u. rewrite Typed.erase. apply (Install.width good). Qed.

Lemma register k gs d : Install.ready k gs -> 0<d -> Generate.represents gs (S d) ->
  exists j ds,instance k gs j ds d.
Proof.
  intros good pos rep.
  destruct (@Install.positive k gs d good rep pos) as (j & ds & lt & run & size).
  pose proof (proj1 good) as ok.
  assert (vis:below (length gs) [j]) by (constructor;[exact lt|constructor]).
  assert (score:pay (scores gs) [j]=d).
  { destruct (@CostTable.public 3 _ _ (map index [j]) (Install.accept good))
      as (xs & r & hit & price).
    cbn [map] in hit. rewrite run in hit. injection hit as <- <-.
    rewrite (Typed.word (Typed.entries gs ok) vis) in price. injection price as same. cbn [pay]. lia. }
  exists j,ds. split;[exact ok|]. split;[exact lt|]. split;[exact size|]. split;[exact score|].
  split.
  - rewrite Realize.concrete,ComposePublic.public,ComposePublic.fixed. split;[exact ok|].
    split;[exact vis|lia].
  - intro b. split;[now apply width|]. split.
    + apply (@HeadDecision.local _ _ _ _ run). intros n _. apply Typed.erase.
    + split;[rewrite <-score;now apply Typed.semantics|]. split.
      * intro f. rewrite Realize.concrete,ComposePublic.public. tauto.
      * split.
        -- intros mode f. rewrite <-score. exact (@ComposeSwitch.evaluate b gs [j] mode f ok vis).
        -- rewrite (@ComposeSwitch.separates b gs [j] ok vis). unfold ComposeSwitch.window.
           now rewrite score.
Qed.

Theorem simultaneous k n targets :
  uniformly k n targets <-> (forall d,targets d -> 0<d) /\ fits k n targets.
Proof.
  split.
  - intros (gs & size & history & bound & all). split.
    + intros d mem. destruct (all d mem) as (j & ds & one). exact (positive one).
    + destruct (@Needed.necessary _ k (@Chronology.chronological _ _ _ history) bound)
        as (t & ch & len & seen).
      exists t. split;[exact ch|]. split;[now rewrite length_table,size in len|].
      intros d mem. destruct (all d mem) as (j & ds & _ & _ & eq & _ & _ & each).
      destruct (each (leaf 0)) as (_ & hit & _). rewrite <-eq. exact (seen _ _ _ hit).
  - intros [pos fit]. destruct (@Install.generate k n targets fit)
      as (gs & good & size & _ & _ & reps).
    exists gs. split;[exact size|]. split.
    + apply ComposeAdmit.public. split;[exact (proj1 good)|].
      split;[apply ComposePublic.cheap|reflexivity].
    + split;[now apply width|]. intros d mem. exact (@register k gs d good (pos d mem) (reps d mem)).
Qed.

Print Assumptions positive.
Print Assumptions width.
Print Assumptions register.
Print Assumptions simultaneous.
