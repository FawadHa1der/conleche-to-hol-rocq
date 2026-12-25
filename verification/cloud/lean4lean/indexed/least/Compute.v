(** Convert a structural count of ordinary contractions to the least
    guarded batch depth. The leading metadata in the final residual
    is an exact receipt, so this needs only one bounded traversal. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple DLeafMachine BottomRawInfer.
From Peel Require Strip.
From Beta Require Batch.
From Relay Require Diagonal Machine GraphResult.
From Least Require Model Open.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma no_tags g e : program g e -> Strip.count e=0.
Proof. intros (k&p&[i|a t|t u]&_&_&->);reflexivity. Qed.

Lemma receipt g e n : program g e -> Diagonal.stationary n e ->
  let d:=Strip.count (Batch.reduce n e) in d<=n /\ Open.least d e.
Proof.
  induction n as [|n ih] in e|-*;intros pg st.
  - cbn [Batch.reduce]. rewrite (@no_tags g e pg). repeat split;auto;lia.
  - destruct (Batch.next e) as [u|] eqn:next.
    + rewrite (@Diagonal.show_step n e u next). cbn [Strip.count].
      destruct (ih u (proj1 (@Open.advance g e u pg next))
        (proj1 (@Open.shift n e u next) st)) as [small first].
      split;[lia|]. now apply (@Open.shift_least g _ e u pg next).
    + rewrite (@Open.still (S n) e next),(@no_tags g e pg).
      split;[lia|]. split;[intros m _;now apply Open.still|intros;lia].
Qed.

Lemma unique i j e : Open.least i e -> Open.least j e -> i=j.
Proof. intros [x a] [y b]. exact (Nat.le_antisymm _ _ (a _ y) (b _ x)). Qed.

Definition meter n e := Strip.count (Batch.reduce n e).
Definition fuel n e := Open.cost (meter n e) e.
Definition value n e := Open.result (meter n e) e.

Theorem from_ticks p n t y : ticks n (forget t) y -> (forall z,~wh_step y z) ->
  meter n (emit p t)<=n /\ Open.least (meter n (emit p t)) (emit p t).
Proof.
  intros steps norm. destruct (Open.somewhere p t) as (g&pg).
  destruct (@ticks_count p n _ y steps t eq_refl) as (u&->&path).
  exact (@receipt g _ n pg (@Open.bounded p n t _ path (proj2 (raw_normal p u) norm))).
Qed.

Section Input.
Variables (bits:nat -> bool) (G:list tree) (t:tm tree) (a:tree).
Hypothesis ty:typed (DLeafSimple.compatible bits) G t a.
Let n:=Model.steps bits G t.

Theorem minimal p :
  meter n (emit p t)<=n /\ Open.least (meter n (emit p t)) (emit p t).
Proof.
  destruct (Model.exact ty) as (y&path&norm). exact (@from_ticks p n t y path norm).
Qed.

Theorem cutoff p k :
  Diagonal.stationary k (emit p t) <-> meter n (emit p t)<=k.
Proof.
  destruct (minimal p) as [_ [st low]]. split;[apply low|].
  intros le m ge. rewrite (st k le). apply st. lia.
Qed.

Theorem public p g env ps f : slots g (length G) -> core_supported env (emit p t)=true ->
  whnf f env ps g (emit p t)=
    if fuel n (emit p t)<=?f then Accept (value n (emit p t)) else Decline OutOfFuel.
Proof.
  intros sg ok. refine (@Open.exact g _ _ _ (proj2 (minimal p)) env ps f ok).
  exists (length G),p,t. exact (conj sg (conj (DLeafMachine.scope ty) eq_refl)).
Qed.

Theorem bounds p :
  meter n (emit p t) < fuel n (emit p t) /\ fuel n (emit p t)<=n+2.
Proof.
  pose proof (Open.price (meter n (emit p t)) (emit p t)) as [lo hi].
  unfold fuel. split;[lia|].
  destruct (Model.exact ty) as (y&path&norm).
  destruct (@ticks_count p n _ y path t eq_refl) as (u&->&steps).
  destruct (Open.somewhere p t) as (g&pg).
  pose proof (@core_complete [] [] g (n+2) _ _ _ pg steps (proj2 (raw_normal p u) norm)
    (le_n _)) as yes.
  rewrite (@Open.core_exact g _ _ pg (proj2 (minimal p))) in yes.
  destruct (Nat.leb_spec (Open.cost (meter n (emit p t)) (emit p t)) (n+2));[assumption|discriminate].
Qed.
End Input.

Definition depth G t:=meter (Model.steps bit G t) (body t).
Definition need G t:=fuel (Model.steps bit G t) (body t).
Definition output G t:=value (Model.steps bit G t) (body t).

Theorem exact G t a : typed (DLeafSimple.compatible bit) G t a ->
  forall env ps g f,slots g (length G) ->
    whnf f env ps g (body t)=if need G t<=?f then Accept (output G t) else Decline OutOfFuel.
Proof.
  intros ty env ps g f sg. exact (@public bit G t a ty bottom g env ps f sg (BottomRawInfer.support _ _)).
Qed.

Lemma closed_fee k t : Arrows.scoped 0 t -> Diagonal.stationary k (body t) ->
  Open.fee (Open.tail k (body t))=1.
Proof.
  induction k as [|k ih] in t|-*;intros sc st;destruct t as [i|a t|t u].
  - cbn in sc. lia.
  - reflexivity.
  - exfalso. destruct (@Machine.tick t u sc) as (v&_&next&_).
    specialize (st 1 ltac:(lia)). rewrite (@Diagonal.show_step 0 _ _ next) in st. discriminate.
  - cbn in sc. lia.
  - reflexivity.
  - destruct (@Machine.tick t u sc) as (v&ok&next&_).
    rewrite (@Open.step_tail k _ _ next). apply ih;[exact ok|]. now apply (@Open.shift k _ _ next).
Qed.

Theorem closed t a : typed (DLeafSimple.compatible bit) [] t a ->
  need [] t=S (depth [] t).
Proof.
  intro ty. change (depth [] t+Open.fee (Open.tail (depth [] t) (body t))=S (depth [] t)).
  rewrite (@closed_fee (depth [] t) t (DLeafMachine.scope ty) (proj1 (proj2 (minimal ty bottom)))). lia.
Qed.

Print Assumptions no_tags.
Print Assumptions receipt.
Print Assumptions unique.
Print Assumptions from_ticks.
Print Assumptions minimal.
Print Assumptions cutoff.
Print Assumptions public.
Print Assumptions bounds.
Print Assumptions exact.
Print Assumptions closed_fee.
Print Assumptions closed.
