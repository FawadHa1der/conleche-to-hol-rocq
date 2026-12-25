(** The graph, selected register and entire expansion trace are
    independent of the type annotation. The same graph supports
    a closed identity argument over every arrow tree. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping EnvDeclTheory.
From Front Require Import HeadScan HeadDecide.
From Front Require HeadDecision.
From Joint Require Import SeedTower ComposeData BottomWorld PrefixMatchBridge.
From Joint Require ComposeTable ComposeCert ComposePublic ComposeEquation SeedInstall.
From Bridge Require Import CostTable.
From Bridge Require Double.
From Count Require Import Chain Generate.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma erase a gs n :
  read (ComposeTable.table a gs) n=read (env_of gs) n.
Proof.
  unfold env_of,read. induction gs as [|w gs ih];[reflexivity|].
  cbn [ComposeTable.table find_decl].
  change (decl_name (ComposeTable.node a (length gs) w)) with (index (length gs)).
  change (decl_name (ComposeTable.node Double.base (length gs) w)) with (index (length gs)).
  destruct (name_eqb n (index (length gs)));[reflexivity|exact ih].
Qed.

Lemma transfer a gs w ds r : ready gs -> decide (env_of gs) w=Some (ds,r) ->
  Double.arity (ComposeTable.table a gs) 2 /\
  decide (ComposeTable.table a gs) w=Some (ds,r).
Proof.
  intros ok run. split.
  - intros n u. rewrite erase. apply (Generate.width ok).
  - apply (@HeadDecision.local _ _ _ _ run). intros n _. apply erase.
Qed.

Lemma select n d : 0<d -> fits n d ->
  exists gs j ds,ready gs /\ length gs=n /\ j<length gs /\
    decide (env_of gs) [index j]=Some (ds,[]) /\ length ds=d.
Proof.
  intros pos (t & c & le & mem).
  destruct (@pad t (S n) (S d) c le mem) as (p & ch & len & hit).
  destruct (compile_chain ch) as (gs & good & size & all).
  destruct (all _ hit) as (i & w & eq & small & short & cost).
  injection eq as <-. destruct w as [|j [|y u]].
  - change ((0%N,@nil name)=(N.of_nat d,[])) in cost. injection cost as zero. lia.
  - destruct (@CostTable.public 3 _ _ [index j] (accept good)) as (ds & r & run & price).
    cbn [map] in cost. rewrite cost in price. injection price as cnt done.
    exists gs,j,ds. split;[exact good|]. split;[lia|]. split;[exact (Forall_inv small)|].
    split;[subst r;exact run|lia].
  - cbn [length] in short. lia.
Qed.

(** Relate the binary scanner table to the independent numeric
    recurrence used by the operational and declarative semantics. *)
Definition agrees gs := forall j,j<length gs ->
  lookup (table (env_of gs)) (index j)=(N.of_nat (nth j (scores gs) 0),[]).

Lemma word gs w : agrees gs -> below (length gs) w ->
  plan (table (env_of gs)) (map index w)=(N.of_nat (pay (scores gs) w),[]).
Proof.
  intros values bounded. induction bounded as [|i u small _ ih];[reflexivity|].
  cbn [map plan pay]. now rewrite (values _ small),ih,Nat2N.inj_add.
Qed.

Lemma entries gs : ComposeData.valid gs -> agrees gs.
Proof.
  induction gs as [|w gs ih];[intros _ j bad;inversion bad|].
  intros [bounded ok] j small. specialize (ih ok). cbn [length] in small.
  cbn [scores]. unfold env_of. cbn [ComposeTable.table table lookup].
  change (decl_name (ComposeTable.node Double.base (length gs) w)) with (index (length gs)).
  destruct (Nat.eq_dec j (length gs)) as [->|less].
  - rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
    rewrite name_eqb_refl,(@Double.front _ _ _ (name_eqb_refl _)).
    unfold charge. fold (env_of gs). rewrite (word ih bounded).
    cbn [bump fst snd nth]. now rewrite Nat2N.inj_succ.
  - rewrite app_nth1 by (rewrite scores_length;lia).
    rewrite SeedInstall.distinct by lia. apply ih;lia.
Qed.

Theorem count gs w ds : ready gs ->
  below (length gs) w -> decide (env_of gs) (map index w)=Some (ds,[]) ->
  length ds=pay (scores gs) w.
Proof.
  intros good bounded run.
  destruct (@CostTable.public 3 _ _ (map index w) (accept good)) as (xs & r & hit & price).
  rewrite run in hit. injection hit as <- <-.
  rewrite (word (entries gs (proj1 good)) bounded) in price. injection price as same. lia.
Qed.

Definition identity b := VLam (A b) (VBVar 0).
Definition certified_trace b gs w d :=
  exists tr E, certified (ComposeTable.table (D b) gs) tr E /\
    VHasType E 0 [] (ComposeCert.invoke w (identity b)) (A (D b)) /\
    ComposeEquation.trace (D b) gs E [] d (ComposeCert.invoke w (identity b)) (identity b).

Lemma semantics b gs w : ComposeData.valid gs -> below (length gs) w ->
  certified_trace b gs w (pay (scores gs) w).
Proof.
  intros ok vis.
  destruct (proj2 (ComposeCert.program b gs w) (conj ok vis)) as (tr & E & state & ty).
  exists tr,E. split;[exact state|]. split;[exact ty|].
  apply (@ComposeEquation.path (D b) gs E [] tr state w (identity b) vis).
  exact (@ComposeCert.identity E [] b (VEnvDeclsWF_to_VEnvWF (history state))).
Qed.

Theorem generate n d : 0<d -> fits n d ->
  exists gs j ds, ComposeData.valid gs /\ length gs=n /\ j<length gs /\
    length ds=d /\ pay (scores gs) [j]=d /\
    forall b,
      Double.arity (ComposeTable.table (D b) gs) 2 /\
      decide (ComposeTable.table (D b) gs) [index j]=Some (ds,[]) /\
      (forall f,ComposePublic.executes b gs [j] f <-> ComposePublic.charge b gs [j]<=f) /\
      certified_trace b gs [j] d.
Proof.
  intros pos fit. destruct (@select n d pos fit) as (gs & j & ds & good & len & lt & run & size).
  pose proof (proj1 good) as ok.
  assert (vis:below (length gs) [j]) by (constructor;[exact lt|constructor]).
  assert (score:pay (scores gs) [j]=d) by (rewrite <-(@count gs [j] ds good vis run);exact size).
  exists gs,j,ds. split;[exact ok|]. split;[exact len|]. split;[exact lt|].
  split;[exact size|]. split;[exact score|]. intro b.
  destruct (@transfer (D b) gs [index j] ds [] good run) as [narrow replay].
  split;[exact narrow|]. split;[exact replay|]. split.
  - intro f. rewrite ComposePublic.public. tauto.
  - rewrite <-score. now apply semantics.
Qed.

Print Assumptions erase.
Print Assumptions transfer.
Print Assumptions select.
Print Assumptions word.
Print Assumptions entries.
Print Assumptions count.
Print Assumptions semantics.
Print Assumptions generate.
