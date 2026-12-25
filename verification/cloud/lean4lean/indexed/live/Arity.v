(** Joint pre-continuation costs in one admitted table at any arity.
    Targets share the entire declaration budget. Zero may be realized
    by a missing name, even with an empty batch. *)
From Stdlib Require Import List Arith NArith Lia Sorting.Sorted.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadDecide.
From Joint Require ComposeTable SeedTower.
From Bridge Require Chronology Double.
From Count Require Spectrum Generate.
From Live Require Import Gates.
From Live Require Needed Install Weights.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition jointly k n (P:nat->Prop) :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    length env=n /\ Double.arity env k /\ forall d,P d -> Spectrum.realizes env d.

Theorem exact k n P : jointly k n P <-> fits k n P.
Proof.
  split.
  - intros (f & rs & env & ok & <- & width & all).
    destruct (@Needed.necessary env k (@Chronology.chronological f rs env ok) width)
      as (t & valid & budget & costs).
    exists t. split;[assumption|]. split;[assumption|].
    intros d hit. destruct (all d hit) as (x & ds & r & route & <-).
    exact (costs x ds r route).
  - intro valid. destruct (@Install.generate k n P valid) as (gs & good & size & ok & width & reps).
    exists 3,(ComposeTable.inputs Double.base gs),(Generate.env_of gs).
    split;[assumption|]. split.
    + unfold Generate.env_of. now rewrite ComposeTable.length_table.
    + split;[assumption|]. intros d hit.
      destruct (@Install.query k gs d good (reps d hit)) as (x & ds & r & route & len & _).
      exists x,ds,r. auto.
Qed.

Theorem scaled k n P : 2<=k ->
  (jointly k n P <-> exists t,Weights.chain k t /\ length t<=S n /\
    StronglySorted gt t /\ forall d,P d -> In (Weights.weight k d) t).
Proof. intro wide. rewrite exact. now apply Weights.exact. Qed.

Corollary singleton k n d : 2<=k ->
  (jointly k n (eq d) <-> exists t,Weights.chain k t /\ length t<=S n /\
    StronglySorted gt t /\ hd 0 t=Weights.weight k d).
Proof. intro wide. rewrite exact. now apply Weights.singleton. Qed.

Theorem binary n P : jointly 2 n P <-> Spectrum.jointly n P.
Proof. reflexivity. Qed.

Theorem unary n P : jointly 1 n P <-> forall d,P d -> d<=n.
Proof. rewrite exact. apply Weights.unary. Qed.

Theorem nullary n P : jointly 0 n P <-> forall d,P d -> d<=Nat.min 1 n.
Proof. rewrite exact. apply Weights.nullary. Qed.

Theorem monotone k j n P : k<=j -> jointly k n P -> jointly j n P.
Proof.
  intros le (f & rs & env & ok & size & width & all).
  exists f,rs,env. split;[assumption|]. split;[assumption|]. split;[|assumption].
  intros x u hit. exact (Nat.le_trans _ _ _ (width x u hit) le).
Qed.

Lemma grows k n : (Double.peak k (S (S n)) < Double.peak (S k) (S (S n)))%N.
Proof.
  induction n as [|n ih].
  - cbn [Double.peak]. rewrite Nat2N.inj_succ. nia.
  - change (N.succ (N.of_nat k * Double.peak k (S (S n))) <
            N.succ (N.of_nat (S k) * Double.peak (S k) (S (S n))))%N.
    rewrite Nat2N.inj_succ. nia.
Qed.

(** Two rows suffice to separate every adjacent pair of arity caps.
    At each larger budget use the larger cap's actual maximum. *)
Theorem strict k n : 2<=n -> exists d,jointly (S k) n (eq d) /\ ~jointly k n (eq d).
Proof.
  destruct n as [|[|n]];try lia. intros _.
  destruct (Double.sharp (S k) (S (S n)) 1) as (ds & r & hit & price).
  exists (length ds). split.
  - exists 3,(Double.batch (S k) (S (S n))),(Double.graph (S k) (S (S n))).
    split;[apply Double.public|]. split;[apply Double.size|]. split;[apply Double.width|].
    intros d <-. exists (SeedTower.index (S n)),ds,r. split;[exact hit|reflexivity].
  - intros (f & rs & env & ok & size & width & all).
    destruct (all _ eq_refl) as (x & es & rest & decision & len).
    pose proof (proj2 (@Double.spectrum k (S (S n)) 1 _) (N.le_refl _)
      f rs env [x] es rest ok size width eq_refl decision) as bound.
    rewrite len,price in bound. change (N.of_nat 1) with 1%N in bound.
    rewrite !N.mul_1_l in bound. pose proof (grows k n). lia.
Qed.

Print Assumptions exact.
Print Assumptions scaled.
Print Assumptions singleton.
Print Assumptions binary.
Print Assumptions unary.
Print Assumptions nullary.
Print Assumptions monotone.
Print Assumptions grows.
Print Assumptions strict.
