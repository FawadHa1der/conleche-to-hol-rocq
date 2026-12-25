(** Exact single-name and shared-table cost spectra. Repeated
    target costs need not use distinct names. *)
From Stdlib Require Import List Arith NArith Lia Sorting.Sorted.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadDecide.
From Joint Require ComposeTable.
From Bridge Require Chronology Double Rigid CostTable.
From Count Require Import Chain.
From Count Require Necessary Generate Normal Gap.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition realizes env d :=
  exists x ds r,decide env [x]=Some (ds,r) /\ length ds=d.
Definition possible n d :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    length env=n /\ Double.arity env 2 /\ realizes env d.

Theorem exact n d : possible n d <-> fits n d.
Proof.
  split.
  - intros (f & rs & env & ok & <- & width & x & ds & r & hit & <-).
    exact (@Necessary.necessary f rs env x ds r ok width hit).
  - intro valid. destruct (Generate.generate valid) as (rs & env & x & ds & r & ok & size & ar & eq & len & _).
    exists 3,rs,env. split;[assumption|]. split;[assumption|]. split;[assumption|].
    exists x,ds,r. auto.
Qed.

Theorem classical n d : possible n d <->
  exists t,chain t /\ length t<=S n /\ StronglySorted gt t /\ hd 0 t=S d.
Proof. rewrite exact. apply Normal.normal. Qed.

Definition jointly n (targets:nat->Prop) :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    length env=n /\ Double.arity env 2 /\ forall d,targets d -> realizes env d.

Lemma pad_all t m : chain t -> length t<=m ->
  exists s,chain s /\ length s=m /\ incl t s.
Proof.
  intros h le. induction le as [|m le (s & ok & len & sub)].
  - exists t. auto using incl_refl.
  - exists ((1+1)::s). split.
    + apply next;[assumption| |];now apply Necessary.unit_register.
    + split;[cbn [length];congruence|now apply incl_tl].
Qed.

Theorem simultaneous n targets : jointly n targets <->
  exists t,chain t /\ length t<=S n /\ StronglySorted gt t /\
    forall d,targets d -> In (S d) t.
Proof.
  split.
  - intros (f & rs & env & ok & <- & width & all).
    pose proof (@Chronology.chronological _ _ _ ok) as ord.
    destruct (@Necessary.simultaneous _ ord width) as (t & good & _ & len & cover).
    destruct (Normal.arrange good) as (s & ch & order & size & same).
    exists s. split;[assumption|]. split;[lia|]. split;[assumption|].
    intros d hit. destruct (all d hit) as (x & ds & r & run & <-).
    apply same. exact (cover _ _ _ run).
  - intros (t & h & len & _ & all).
    destruct (@pad_all t (S n) h len) as (s & ch & size & sub).
    destruct (Generate.compile_chain ch) as (gs & good & eq & reps).
    exists 3,(ComposeTable.inputs Double.base gs),(Generate.env_of gs).
    split;[now apply Generate.accept|]. split.
    + unfold Generate.env_of. rewrite ComposeTable.length_table. lia.
    + split;[now apply Generate.width|]. intros d hit.
      destruct (@Generate.query gs d good (reps _ (sub _ (all d hit)))) as (x & ds & r & route & amt & _).
      exists x,ds,r. auto.
Qed.

Theorem second n :
  possible (S (S n)) (3*2^n-1) /\
  forall d,possible (S (S n)) d -> S d<4*2^n -> S d<=3*2^n.
Proof.
  split;[apply exact,Gap.runner_up|]. intros d poss lt.
  apply exact,Gap.possible in poss. lia.
Qed.

(** Every limit strictly inside the final gap has exactly the same
    timeout set at this row count. Equality at the lower endpoint
    is on weights, i.e. the expansion count plus one. *)
Theorem cutoff f rs env n x ds r cap :
  check_declarations f [] rs=Accept env -> length env=S (S n) ->
  Double.arity env 2 -> decide env [x]=Some (ds,r) ->
  3*2^n<=cap -> cap<4*2^n ->
  (cap<=length ds <-> Rigid.ladder_at env 2 (S n) x /\ r=[]).
Proof.
  intros ok size width hit lo hi.
  pose proof (@Necessary.necessary _ _ _ _ _ _ ok width hit) as fits'.
  rewrite size in fits'. apply Gap.possible in fits'.
  rewrite <-(@Rigid.extremal env 2 (S n) x ds r
    (@Chronology.chronological _ _ _ ok) width ltac:(lia) size hit).
  pose proof (Double.two (S (S n))) as p.
  change (Double.peak 2 (S (S n))+1=(N.of_nat 2)^(N.of_nat (S (S n))))%N in p. rewrite <-Nat2N.inj_pow in p. rewrite !Nat.pow_succ_r' in p. lia.
Qed.

Print Assumptions exact.
Print Assumptions classical.
Print Assumptions pad_all.
Print Assumptions simultaneous.
Print Assumptions second.
Print Assumptions cutoff.
