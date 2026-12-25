(** Normalize the unscaled expansion counts first. Each gate output
    strictly exceeds every argument, even for empty and unary gates.
    A fixed arity k>=2 then allows a strictly increasing affine change
    of scale. Pad a short operand list by unused zero-cost registers. *)
From Stdlib Require Import List Arith Lia Sorting.Sorted.
From Live Require Import Gates.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma argument x xs : In x xs -> x<=total xs.
Proof.
  unfold total. induction xs as [|a xs ih];[contradiction|].
  cbn [fold_right]. intros [<-|hit];[lia|specialize (ih hit);lia].
Qed.

Lemma above h t x : StronglySorted gt (h::t) -> h<x ->
  StronglySorted gt (x::h::t).
Proof.
  intros sorted taller. constructor;[assumption|].
  inversion sorted as [|? ? _ all];subst. constructor;[exact taller|].
  apply Forall_forall. intros y hit.
  apply Forall_forall with (x:=y) in all;[lia|exact hit].
Qed.

Lemma insert k t : circuit k t -> StronglySorted gt t ->
  forall xs,length xs<=k -> incl xs t ->
  exists s,circuit k s /\ StronglySorted gt s /\ length s<=S (length t) /\
    forall x,In x s <-> In x (S (total xs)::t).
Proof.
  induction 1 as [|t u ok ih len sub];intros sorted xs width old.
  - exists (S (total xs)::[0]). split;[apply gate;[constructor|assumption|assumption]|].
    split;[apply above;[exact sorted|lia]|]. split;reflexivity.
  - assert (prior:circuit k (S (total u)::t)) by now apply gate.
    destruct (Nat.lt_trichotomy (total u) (total xs)) as [lt|[eq|gt0]].
    + exists (S (total xs)::S (total u)::t). split;[now apply gate|].
      split;[apply above;[exact sorted|lia]|]. split;reflexivity.
    + exists (S (total u)::t). split;[assumption|]. split;[assumption|].
      split;[lia|]. intro x. rewrite eq. cbn [In]. tauto.
    + inversion sorted as [|? ? tail bound];subst.
      assert (smaller:incl xs t).
      { intros x i. destruct (old x i) as [eq|hit];[pose proof (argument x xs i);lia|exact hit]. }
      destruct (ih tail xs width smaller) as (s & good & order & size & mem).
      exists (S (total u)::s). split.
      * apply gate;[assumption|assumption|].
        intros x i. apply mem. right. exact (sub x i).
      * split.
        -- constructor;[exact order|]. apply Forall_forall. intros x hit.
           apply mem in hit as [<-|seen];[lia|].
           now apply Forall_forall with (x:=x) in bound.
        -- split;[cbn [length];lia|]. intro x. cbn [In]. rewrite mem. cbn [In]. tauto.
Qed.

Theorem arrange k t : circuit k t ->
  exists s,circuit k s /\ StronglySorted gt s /\ length s<=length t /\
    forall x,In x s <-> In x t.
Proof.
  induction 1 as [|t u ok ih len sub].
  - exists [0]. split;[constructor|]. split;[repeat constructor|]. split;reflexivity.
  - destruct ih as (s & good & sorted & size & mem).
    assert (prior:incl u s) by (intros x i;apply mem;exact (sub _ i)).
    destruct (@insert k s good sorted u len prior) as (r & valid & order & bound & seen).
    exists r. split;[assumption|]. split;[assumption|].
    split;[cbn [length];lia|]. intro x. rewrite seen. cbn [In]. now rewrite mem.
Qed.

Definition weight k d := (k-1)*d+1.
Inductive chain (k:nat) : list nat -> Prop :=
| unit : chain k [1]
| add : forall t xs,chain k t -> length xs=k -> incl xs t -> chain k (total xs::t).

Lemma cost_sum k xs : total (map (weight k) xs)=(k-1)*total xs+length xs.
Proof.
  unfold total,weight. induction xs as [|x xs ih];[cbn;lia|].
  cbn [map fold_right length]. rewrite ih,Nat.mul_add_distr_l. lia.
Qed.

Lemma cost_gate k xs : 1<=k -> length xs=k ->
  total (map (weight k) xs)=weight k (S (total xs)).
Proof.
  intros pos len. rewrite cost_sum,len. unfold weight. rewrite Nat.mul_succ_r. lia.
Qed.

Lemma free k t : circuit k t -> In 0 t.
Proof. induction 1;[now left|now right]. Qed.

Lemma pad k t xs : circuit k t -> length xs<=k -> incl xs t ->
  exists ys,length ys=k /\ incl ys t /\ total ys=total xs.
Proof.
  intros ok le sub. exists (xs++repeat 0 (k-length xs)).
  split;[rewrite length_app,repeat_length;lia|]. split.
  - intros x hit. apply in_app_or in hit as [i|i];[exact (sub _ i)|].
    apply repeat_spec in i. subst x. exact (free ok).
  - unfold total. rewrite fold_right_app.
    assert (zeros:forall n,fold_right Nat.add 0 (repeat 0 n)=0).
    { induction n;[reflexivity|exact IHn]. }
    now rewrite zeros.
Qed.

Lemma encode k t : 1<=k -> circuit k t -> chain k (map (weight k) t).
Proof.
  intro pos. induction 1 as [|t u ok ih len sub].
  - cbn [map]. replace (weight k 0) with 1 by (unfold weight;lia). constructor.
  - destruct (pad ok len sub) as (ys & size & prior & eq).
    cbn [map]. rewrite <-eq,<-(@cost_gate k ys pos size).
    apply add;[assumption|now rewrite length_map|]. now apply incl_map.
Qed.

Lemma lift_list k t u : incl u (map (weight k) t) ->
  exists xs,map (weight k) xs=u /\ incl xs t.
Proof.
  induction u as [|a u ih];intro sub.
  - exists []. split;[reflexivity|intros y []].
  - destruct (ih (fun x i=>sub x (or_intror i))) as (xs & <- & old).
    pose proof (sub a (or_introl eq_refl)) as head.
    apply in_map_iff in head as (d & <- & mem). exists (d::xs).
    split;[reflexivity|]. intros x [<-|i];[assumption|apply old;assumption].
Qed.

Lemma decode k t : 1<=k -> chain k t -> exists s,circuit k s /\ map (weight k) s=t.
Proof.
  intro pos. induction 1 as [|t u ok (s & good & <-) len sub].
  - exists [0]. split;[constructor|]. cbn [map]. f_equal. unfold weight. lia.
  - destruct (@lift_list k s u sub) as (xs & <- & prior). rewrite length_map in len.
    exists (S (total xs)::s). split;[apply gate;try assumption;lia|].
    cbn [map]. now rewrite (@cost_gate k xs pos len).
Qed.

Lemma sorted k t : 2<=k -> StronglySorted gt t -> StronglySorted gt (map (weight k) t).
Proof.
  intro wide. induction 1 as [|a t order ih all];[constructor|].
  cbn [map]. constructor;[exact ih|]. apply Forall_forall.
  intros y hit. apply in_map_iff in hit as (x & <- & i).
  apply Forall_forall with (x:=x) in all;[unfold weight;nia|exact i].
Qed.

Theorem exact k n P : 2<=k ->
  (fits k n P <-> exists t,chain k t /\ length t<=S n /\ StronglySorted gt t /\
     forall d,P d -> In (weight k d) t).
Proof.
  intro wide. split.
  - intros (t & valid & bound & all).
    destruct (arrange valid) as (s & good & order & len & mem).
    exists (map (weight k) s). split;[apply encode;auto;lia|].
    split;[rewrite length_map;lia|]. split;[now apply sorted|].
    intros d hit. apply in_map. apply mem,all. assumption.
  - intros (t & valid & bound & _ & all).
    destruct (@decode k t ltac:(lia) valid) as (s & good & <-).
    rewrite length_map in bound. exists s. split;[assumption|]. split;[assumption|].
    intros d hit. specialize (all d hit). apply in_map_iff in all as (x & eq & mem).
    unfold weight in eq. replace d with x by nia. assumption.
Qed.

Lemma suffix k t : chain k t -> StronglySorted gt t ->
  forall x,In x t -> exists s,chain k s /\ length s<=length t /\
    StronglySorted gt s /\ hd 0 s=x.
Proof.
  induction 1 as [|t u ok ih len sub];intros order x hit.
  - destruct hit as [<-|[]]. exists [1]. auto using unit.
  - destruct hit as [<-|i].
    + exists (total u::t). split;[now apply add|]. auto.
    + inversion order as [|? ? tail _];subst.
      destruct (ih tail x i) as (s & good & size & sort & top).
      exists s. split;[assumption|]. split;[cbn [length];lia|auto].
Qed.

Corollary singleton k n d : 2<=k ->
  (fits k n (eq d) <-> exists t,chain k t /\ length t<=S n /\
     StronglySorted gt t /\ hd 0 t=weight k d).
Proof.
  intro wide. rewrite exact by exact wide. split.
  - intros (t & valid & size & order & all).
    destruct (@suffix k t valid order _ (all d eq_refl)) as (s & good & len & sort & top).
    exists s. split;[assumption|]. split;[lia|auto].
  - intros (t & valid & size & order & top). exists t.
    split;[assumption|]. split;[assumption|]. split;[assumption|].
    intros y <-. destruct t as [|x t];[inversion valid|now left].
Qed.

(** For k<=1 the scale collapses, so analyze counts directly. *)
Lemma narrow k t : k<=1 -> circuit k t ->
  forall x,In x t -> x<length t /\ (k=0 -> x<=1).
Proof.
  intro cap. induction 1 as [|t u ok ih len sub];intros x hit.
  - destruct hit as [<-|[]]. cbn. auto.
  - cbn [length]. destruct hit as [<-|i].
    + destruct u as [|a [|b u]].
      * pose proof (proj1 (ih 0 (free ok))). change (1<S (length t) /\ (k=0 -> 1<=1)). lia.
      * cbn [length] in len. specialize (ih a (sub a (or_introl eq_refl))).
        unfold total. cbn [fold_right]. lia.
      * cbn [length] in len. lia.
    + specialize (ih x i). lia.
Qed.

Lemma line n : exists t,circuit 1 t /\ length t=S n /\ forall d,d<=n -> In d t.
Proof.
  induction n as [|n (t & ok & len & all)].
  - exists [0]. split;[constructor|]. split;[reflexivity|]. intros d le. left. lia.
  - exists (S n::t). split.
    + replace (S n) with (S (total [n])) by (unfold total;cbn;lia).
      apply gate;[assumption|reflexivity|]. intros x [<-|[]]. apply all. lia.
    + split;[cbn [length];congruence|]. intros d le.
      destruct (Nat.eq_dec (S n) d) as [eq|ne];[now left|right;apply all;lia].
Qed.

Theorem unary n P : fits 1 n P <-> forall d,P d -> d<=n.
Proof.
  split.
  - intros (t & good & len & all) d hit.
    pose proof (@narrow 1 t ltac:(lia) good d (all d hit)). lia.
  - intro bound. destruct (line n) as (t & good & size & all).
    exists t. split;[assumption|]. split;[lia|]. intros d hit. now apply all,bound.
Qed.

Theorem nullary n P : fits 0 n P <-> forall d,P d -> d<=Nat.min 1 n.
Proof.
  split.
  - intros (t & good & len & all) d hit.
    pose proof (@narrow 0 t ltac:(lia) good d (all d hit)). lia.
  - intro bound. destruct n as [|n].
    + exists [0]. split;[constructor|]. split;[reflexivity|].
      intros d hit. specialize (bound _ hit). left. lia.
    + exists [1;0]. split.
      * exact (@gate 0 [0] [] (initial 0) (Nat.le_refl _) (fun x i=>False_rect _ i)).
      * split;[cbn [length];lia|]. intros d hit. specialize (bound _ hit).
        cbn [In]. lia.
Qed.

Print Assumptions argument.
Print Assumptions above.
Print Assumptions insert.
Print Assumptions arrange.
Print Assumptions cost_sum.
Print Assumptions cost_gate.
Print Assumptions free.
Print Assumptions pad.
Print Assumptions encode.
Print Assumptions lift_list.
Print Assumptions decode.
Print Assumptions sorted.
Print Assumptions exact.
Print Assumptions suffix.
Print Assumptions singleton.
Print Assumptions narrow.
Print Assumptions line.
Print Assumptions unary.
Print Assumptions nullary.
