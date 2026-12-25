(** Every positive cost attainable by a publicly admitted binary
    forwarding table occurs on a closed, certified identity program.
    One graph and one head trace work at all tree annotations.
    Checking fuel and the evaluator's round cap are separate bounds. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadDecide.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposeAdmit ComposePublic ComposeSwitch.
From Bridge Require Double CostTable.
From Count Require Chain Generate Typed Spectrum.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition admitted b gs j f :=
  check_declarations f [] (inputs (D b) gs)=Accept (table (D b) gs) /\
  check f (table (D b) gs) [] empty_context (calls [j] (body (ident b))) (paint (D b))=Accept tt.

Lemma concrete b gs j f : admitted b gs j f <-> ComposePublic.executes b gs [j] f.
Proof.
  split.
  - intros both. exists (table (D b) gs). exact both.
  - intros (env & ok & term).
    pose proof (proj1 (ComposeAdmit.public _ _ _ _) ok) as [_ [_ ->]]. unfold admitted. auto.
Qed.

Definition execution b gs j d :=
  (forall mode f,
    whnf_method (checker_mode mode f (table (D b) gs) []) empty_context
      (calls [j] (body (ident b)))=
    if ComposeSwitch.sufficient d f && (d<?whnf_round_limit mode)
    then Accept (body (ident b)) else Decline OutOfFuel) /\
  (ComposeSwitch.switches (table (D b) gs) empty_context (calls [j] (body (ident b))) <->
     normal_whnf_rounds<=d /\ d<eager_whnf_rounds).

Definition instance gs j ds d :=
  valid gs /\ j<length gs /\ length ds=d /\ pay (scores gs) [j]=d /\
  admitted (leaf 0) gs j 2 /\
  forall b,
    Double.arity (table (D b) gs) 2 /\
    decide (table (D b) gs) [index j]=Some (ds,[]) /\
    Typed.certified_trace b gs [j] d /\
    (forall f,admitted b gs j f <-> ComposePublic.charge b gs [j]<=f) /\
    execution b gs j d.

Definition uniform n d := exists gs j ds,length gs=n /\ instance gs j ds d.

Lemma complete gs j ds d : valid gs -> j<length gs -> length ds=d -> pay (scores gs) [j]=d ->
  (forall b, Double.arity (table (D b) gs) 2 /\
     decide (table (D b) gs) [index j]=Some (ds,[]) /\
     (forall f,ComposePublic.executes b gs [j] f <-> ComposePublic.charge b gs [j]<=f) /\
     Typed.certified_trace b gs [j] d) ->
  instance gs j ds d.
Proof.
  intros ok lt len price all.
  assert (vis:below (length gs) [j]) by (constructor;[exact lt|constructor]).
  split;[exact ok|]. split;[exact lt|]. split;[exact len|]. split;[exact price|]. split.
  - rewrite concrete,(proj1 (proj2 (proj2 (all (leaf 0))))),ComposePublic.fixed. lia.
  - intro b. destruct (all b) as (arity & hit & threshold & cert).
    split;[exact arity|]. split;[exact hit|]. split;[exact cert|]. split.
    + intro f. now rewrite concrete,threshold.
    + split.
      * intros mode f. rewrite <-price. exact (@ComposeSwitch.evaluate b gs [j] mode f ok vis).
      * rewrite (@ComposeSwitch.separates b gs [j] ok vis). unfold ComposeSwitch.window.
        now rewrite price.
Qed.

Lemma realize n d : 0<d -> Spectrum.possible n d -> uniform n d.
Proof.
  intros pos poss. apply Spectrum.exact in poss.
  destruct (@Typed.generate n d pos poss) as (gs & j & ds & ok & len & lt & size & score & all).
  exists gs,j,ds. split;[exact len|]. now apply complete.
Qed.

Lemma possible n d : uniform n d -> Spectrum.possible n d.
Proof.
  intros (gs & j & ds & len & ok & lt & size & score & [history _] & all).
  destruct (all (leaf 0)) as (arity & run & _).
  exists 2,(inputs (D (leaf 0)) gs),(table (D (leaf 0)) gs).
  split;[exact history|]. split;[now rewrite length_table|]. split;[exact arity|].
  exists (index j),ds,[]. auto.
Qed.

Theorem exact n d : 0<d -> (uniform n d <-> Spectrum.possible n d).
Proof. intro pos. split;[apply possible|now apply realize]. Qed.

(** The absent name used to realize zero in the unrestricted spectrum
    cannot be the in-range register of a closed identity program. *)
Lemma positive gs j ds d : instance gs j ds d -> 0<d.
Proof.
  intros (_ & lt & _ & <- & _). cbn [pay]. rewrite Nat.add_0_r.
  induction gs as [|w gs ih];[inversion lt|]. cbn [scores]. cbn [length] in lt.
  destruct (Nat.eq_dec j (length gs)) as [->|neq].
  - rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
    cbn [nth]. lia.
  - rewrite app_nth1 by (rewrite scores_length;lia). apply ih. lia.
Qed.

Theorem characterize n d : uniform n d <-> 0<d /\ Spectrum.possible n d.
Proof.
  split.
  - intro witness. split;[|now apply possible].
    destruct witness as (gs & j & ds & _ & one). exact (positive one).
  - intros [pos poss]. now apply realize.
Qed.

(** Simultaneous compilation. Only the query register and its trace
    vary with the requested cost. Even the empty target family has an
    admitted supporting table of the prescribed size. *)
Definition uniformly n (targets:nat->Prop) :=
  exists gs,length gs=n /\
    check_declarations 2 [] (inputs (D (leaf 0)) gs)=Accept (table (D (leaf 0)) gs) /\
    Double.arity (table (D (leaf 0)) gs) 2 /\
    forall d,targets d -> exists j ds,instance gs j ds d.

Lemma register gs d : Generate.ready gs -> 0<d -> Generate.represents gs (S d) ->
  exists j ds,instance gs j ds d.
Proof.
  intros good pos (i & w & eq & small & short & cost).
  injection eq as <-. destruct w as [|j [|y u]].
  - change ((0%N,@nil name)=(N.of_nat d,[])) in cost. injection cost as zero. lia.
  - destruct (@CostTable.public 3 _ _ [index j] (Generate.accept good)) as (ds & r & run & price).
    cbn [map] in cost. rewrite cost in price. injection price as cnt done. subst r.
    assert (size:length ds=d) by lia.
    pose proof (proj1 good) as ok.
    pose proof (@Typed.count gs [j] ds good small run) as score.
    exists j,ds. apply complete;[exact ok|exact (Forall_inv small)|exact size|lia|].
    intro b. destruct (@Typed.transfer (D b) gs [index j] ds [] good run) as [width replay].
    split;[exact width|]. split;[exact replay|]. split.
    + intro f. rewrite ComposePublic.public. tauto.
    + rewrite <-size,score. now apply Typed.semantics.
  - cbn [length] in short. lia.
Qed.

Theorem simultaneous n targets :
  uniformly n targets <-> (forall d,targets d -> 0<d) /\ Spectrum.jointly n targets.
Proof.
  split.
  - intros (gs & len & history & width & all). split.
    + intros d mem. destruct (all d mem) as (j & ds & one). exact (positive one).
    + exists 2,(inputs (D (leaf 0)) gs),(table (D (leaf 0)) gs).
      split;[exact history|]. split;[now rewrite length_table|]. split;[exact width|].
      intros d mem. destruct (all d mem) as (j & ds & _ & _ & size & _ & _ & each).
      destruct (each (leaf 0)) as (_ & hit & _). exists (index j),ds,[]. auto.
  - intros [pos joint]. apply Spectrum.simultaneous in joint.
    destruct joint as (t & ch & le & _ & cover).
    destruct (@Spectrum.pad_all t (S n) ch le) as (s & chain & len & sub).
    destruct (Generate.compile_chain chain) as (gs & good & size & reps).
    exists gs. split;[lia|]. split.
    + apply ComposeAdmit.public. split;[exact (proj1 good)|].
      split;[apply ComposePublic.cheap|reflexivity].
    + split.
      * intros x u. rewrite Typed.erase. apply (Generate.width good).
      * intros d hit. exact (@register gs d good (pos _ hit) (reps _ (sub _ (cover d hit)))).
Qed.

Print Assumptions concrete.
Print Assumptions complete.
Print Assumptions realize.
Print Assumptions possible.
Print Assumptions exact.
Print Assumptions positive.
Print Assumptions characterize.
Print Assumptions register.
Print Assumptions simultaneous.
