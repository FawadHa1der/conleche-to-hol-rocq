(** Joint availability, including arbitrary stopped paths. Every
    demanded length shares the same table. For typed probes the
    graph, register and trace work at every arrow tree. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData.
From Joint Require ComposePublic ComposeTable.
From Front Require Import HeadDecide.
From Bridge Require CostTable.
From Count Require Limits.
From Live Require Needed Boundaries.
From Peel Require Strip Lookup Family Hidden Admission.
From Slots Require Import Implement Envelope.
From Slots Require Compile Peak.
From Forty Require Witness.
From Zeta Require Import Enumerate.
From Zeta Require Gaps.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition queries env xs := forall d,In d xs -> exists x ds r,
  decide (Strip.erase env) [x]=Some (ds,r) /\ length ds=d.
Definition shared c xs := exists f rs env,
  check_declarations f [] rs=Accept env /\ operands env<=c /\ queries env xs.
Definition instances gs xs := forall d,In d xs -> exists j ds,Family.instance gs j ds d.
Definition typed c xs := exists gs,valid gs /\ expense gs<=c /\ instances gs xs.
Definition narrow k n env := length env<=S n /\ Forall (fun d=>Compile.width d<=k) (Strip.erase env).
Definition restricted k n c xs := exists f rs env,
  check_declarations f [] rs=Accept env /\ operands env<=c /\ narrow k n env /\ queries env xs.
Definition limits k n (gs:graph) := length gs<=S n /\ wide k gs.
Definition capped k n c xs := exists gs,
  valid gs /\ expense gs<=c /\ limits k n gs /\ instances gs xs.

Lemma scores_iff gs xs : valid gs -> (instances gs xs <-> incl xs (scores gs)).
Proof.
  intro ok. split;intros all d want.
  - destruct (all d want) as (j & ds & site).
    pose proof (@Implement.paid _ _ _ _ site) as price.
    destruct site as (_ & checked & _). unfold Family.site in checked.
    apply Admission.site in checked as (_ & vis & _).
    cbn [pay] in price. rewrite Nat.add_0_r in price. rewrite <-price.
    apply nth_In. rewrite scores_length. exact (Forall_inv vis).
  - destruct (In_nth _ _ 0 (all d want)) as (j & lt & hit).
    rewrite scores_length in lt.
    destruct (@Implement.implement gs j ok lt) as (ds & yes).
    replace (pay (scores gs) [j]) with d in yes by (cbn [pay];lia).
    now exists j,ds.
Qed.

Theorem typed_exact c xs : typed c xs <-> test c xs=true.
Proof.
  rewrite Enumerate.exact. split;intros (gs & good & cost & all);exists gs.
  - split;[assumption|]. split;[assumption|]. now apply scores_iff.
  - split;[assumption|]. split;[assumption|]. now apply scores_iff.
Qed.

Theorem typed_run k n c xs : capped k n c xs <-> run k n c xs=true.
Proof.
  rewrite bounded. split.
  - intros (gs & ok & cost & [len width] & all).
    exists gs. split;[assumption|]. split;[assumption|]. split;[assumption|].
    split;[assumption|]. now apply scores_iff.
  - intros (gs & ok & cost & len & width & all).
    exists gs. split;[assumption|]. split;[assumption|].
    split;[now split|]. now apply scores_iff.
Qed.

Lemma reads gs xs : instances gs xs -> queries (Hidden.rows (D (leaf 0)) gs) xs.
Proof.
  intros all d want. destruct (all d want) as (j & ds & len & _ & run).
  exists (index j),ds,[]. split;[exact (proj1 (run (leaf 0)))|assumption].
Qed.

Lemma widths k a gs : wide k gs ->
  Forall (fun d=>Compile.width d<=k) (Strip.erase (Hidden.rows a gs)).
Proof.
  rewrite Hidden.recover. intros width. induction width;[constructor|].
  cbn [ComposeTable.table]. constructor;[now rewrite Compile.node_width|assumption].
Qed.

(** Compile with row-wise bounds, retaining an empty row for each
    unreadable entry. Only the reached prefix of a word is needed. *)
Lemma compile env k : Forall (fun d=>Compile.width d<=k) env ->
  exists gs,valid gs /\ length gs=length env /\ expense gs<=Compile.calls env /\
    wide k gs /\ Compile.covers (scores gs) (CostTable.table env).
Proof.
  intro shape. induction shape as [|d env fee prior (gs & ok & len & cost & cap & all)].
  - exists []. split;[exact I|]. split;[reflexivity|]. split;[reflexivity|].
    split;[constructor|]. intro x. left. reflexivity.
  - destruct (@Compile.one (scores gs) (CostTable.table env) d all) as (v & good & bill & eq).
    rewrite scores_length in good. exists (v::gs). split;[now split|].
    split;[cbn [length];congruence|]. split.
    + change (length v+expense gs<=Compile.width d+Compile.calls env). lia.
    + split;[constructor;[lia|assumption]|].
      intro x. unfold Needed.price. cbn [scores CostTable.table CostTable.lookup].
      destruct (name_eqb x (decl_name d)).
      * destruct eq as [zero|succ];[now left|right;apply in_or_app;right;now left].
      * destruct (all x) as [zero|mem];[now left|right;apply in_or_app;now left].
Qed.

Lemma collect f rs env xs gs : (forall d,In d xs -> 0<d) ->
  check_declarations f [] rs=Accept env -> queries env xs ->
  Compile.covers (scores gs) (CostTable.table (Strip.erase env)) -> incl xs (scores gs).
Proof.
  intros pos ok all cover d want. destruct (all d want) as (x & ds & r & hit & len).
  specialize (cover x). rewrite (@Needed.spelled _ _ _ _ (@Lookup.admitted _ _ _ ok) hit),len in cover.
  destruct cover as [zero|mem];[pose proof (pos d want);lia|assumption].
Qed.

Theorem public c xs : (forall d,In d xs -> 0<d) -> (shared c xs <-> test c xs=true).
Proof.
  intros pos. split.
  - intros (f & rs & env & ok & room & asks).
    destruct (Compile.compile (Strip.erase env)) as (gs & good & _ & cost & cover).
    apply Enumerate.exact. exists gs. split;[exact good|].
    split;[exact (Nat.le_trans _ _ _ cost room)|exact (@collect _ _ _ _ _ pos ok asks cover)].
  - intro yes. apply typed_exact in yes as (gs & good & cost & probes).
    exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
    split;[apply Hidden.public;[assumption|apply ComposePublic.cheap]|].
    split;[now rewrite charge|now apply reads].
Qed.

Theorem public_run k n c xs : (forall d,In d xs -> 0<d) ->
  (restricted k n c xs <-> run k n c xs=true).
Proof.
  intros pos. split.
  - intros (f & rs & env & ok & room & [len cap] & asks).
    destruct (@compile _ _ cap) as (gs & good & size & cost & width & cover).
    apply bounded. exists gs. split;[exact good|]. split;[exact (Nat.le_trans _ _ _ cost room)|].
    split;[rewrite size;unfold Strip.erase;now rewrite length_map|].
    split;[assumption|exact (@collect _ _ _ _ _ pos ok asks cover)].
  - intro yes. apply typed_run in yes as (gs & good & cost & [len width] & probes).
    exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
    split;[apply Hidden.public;[assumption|apply ComposePublic.cheap]|].
    split;[now rewrite charge|]. split;[split;[now rewrite Hidden.size|now apply widths]|now apply reads].
Qed.

Theorem singleton c d : 0<d -> c<=6 ->
  (shared c [d] <-> d<=Peak.peak c /\ (c=6 -> d<>14)) /\
  (typed c [d] <-> d<=Peak.peak c /\ (c=6 -> d<>14)).
Proof.
  intros pos small. rewrite public,typed_exact,(@Gaps.spectrum c d small);[lia|now intros x [<-|[]]].
Qed.

Theorem fourteen c : (shared c [14] <-> 7<=c) /\ (typed c [14] <-> 7<=c).
Proof.
  rewrite public,typed_exact,Gaps.fourteen;[tauto|intros x [<-|[]];lia].
Qed.

Theorem pair c : (shared c [3;5] <-> 4<=c) /\ (typed c [3;5] <-> 4<=c).
Proof.
  rewrite public,typed_exact,Gaps.pair;[tauto|intros x [<-|[<-|[]]];lia].
Qed.

Definition targets:=[eager_whnf_rounds;Nat.pred eager_whnf_rounds;
                     normal_whnf_rounds;Nat.pred normal_whnf_rounds].

(** A separate witness for the width question. Register 16
    holds 199999 and register 17 holds 499999. *)
Definition tree3 : graph := rev
  [[];[0];[1;1];[2;2];[3;3;3];[4;4];[5;5;4];[6;6;6];[7;7];[8;8;8];
   [9;9];[10;10];[11;11];[12;12];[13;13];[14];[14;14];[16;16;15];[17;17];[18]].

Lemma shape : expense tree3=40 /\ length tree3=20 /\ valid tree3 /\ wide 3 tree3.
Proof. vm_compute. repeat constructor. Qed.

Theorem uses : instances tree3 targets.
Proof.
  destruct shape as (_ & len & ok & _).
  intros d [<-|[<-|[<-|[<-|[]]]]].
  - exists 19. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.eager_cost. vm_compute. reflexivity.
  - exists 18. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.eager_cost. vm_compute. reflexivity.
  - exists 15. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.normal_cost. vm_compute. reflexivity.
  - exists 14. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.normal_cost. vm_compute. reflexivity.
Qed.

Theorem ternary k : 3<=k -> capped k 19 40 targets.
Proof.
  intro le. destruct shape as (cost & len & valid & width).
  exists tree3. split;[assumption|]. split;[lia|]. split;[|exact uses].
  split;[lia|]. eapply Forall_impl;[|exact width]. cbn. intros;lia.
Qed.

Print Assumptions scores_iff.
Print Assumptions typed_exact.
Print Assumptions typed_run.
Print Assumptions reads.
Print Assumptions widths.
Print Assumptions compile.
Print Assumptions collect.
Print Assumptions public.
Print Assumptions public_run.
Print Assumptions singleton.
Print Assumptions fourteen.
Print Assumptions pair.
Print Assumptions shape.
Print Assumptions uses.
Print Assumptions ternary.
