(** For a closed arrow-labelled program the outer parameter cannot
    occur at the end of a spine. The guard therefore never prevents
    a batch. The probe's visible body computes the exact WHNF. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView.
From Joint Require Import PrefixMatchAlias SeedTower.
From Joint Require BottomRawInfer PolicyCore PolicyImage PolicyTrace Reopen.
From Front Require Import HeadScan HeadStep.
From Bridge Require Chronology CostTable Observe.
From Live Require Suspend Probe Twins.
From Peel Require Strip.
From Beta Require Batch.
From Relay Require Rewrite Semantics.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma guard t d xs : Arrows.scoped d t -> Batch.guarded (body t) xs d=true.
Proof.
  induction t in d,xs|-*;intro scope.
  - destruct xs;[reflexivity|]. change (negb (i=?d)=true).
    apply negb_true_iff,Nat.eqb_neq. cbn in scope. lia.
  - rewrite BottomView.lambda. destruct xs;[reflexivity|]. now apply IHt.
  - destruct xs;reflexivity.
Qed.

Lemma spine t args : Arrows.scoped 0 t ->
  exists a u xs,Arrows.scoped 1 u /\
    core_spine (body t) args=(ELam NameAnon BDefault (paint a) (body u),xs).
Proof.
  induction t in args|-*;intro sc.
  - cbn in sc;lia.
  - rewrite BottomView.lambda. exists a,t,args. now split.
  - exact (IHt1 (body t2::args) (proj1 sc)).
Qed.

Definition bare k t:=Strip.bare (Batch.reduce k (body t)).
Definition report z:=if Suspend.frozen z then Accept z else Decline OutOfFuel.

Lemma tick t u : Arrows.scoped 0 (Arrows.app t u) ->
  exists v,Arrows.scoped 0 v /\ Batch.next (body (Arrows.app t u))=Some (body v) /\
    forall env ps g f,core (S f) env ps g (body (Arrows.app t u))=core f env ps g (body v).
Proof.
  intro sc. destruct (@spine t [body u] (proj1 sc)) as (a & w & xs & scope & hit).
  pose proof (Reopen.spine_rebuild hit) as back.
  change (core_apps (ELam NameAnon BDefault (paint a) (body w)) xs=body (Arrows.app t u)) in back.
  destruct xs as [|x xs];[discriminate|].
  destruct (ArrowReader.batch NameAnon BDefault (paint a) (body w) x xs) as (z & step & rest).
  rewrite back in step.
  destruct (proj1 (@raw_image bottom (Arrows.app t u) _) (VRTC_head step rest)) as (v & path & eq).
  exists v. split;[exact (label_scope_steps sc path)|]. split.
  - change (Batch.next (EApp (body t) (body u))=Some (body v)).
    cbn [Batch.next core_spine]. rewrite hit,(@guard w 1 xs scope).
    exact (f_equal Some eq).
  - intros env ps g f. rewrite <-back,apply_batch. now rewrite eq.
Qed.

Theorem simulate k t env ps g : Arrows.scoped 0 t ->
  parse (bare k t)=None /\ core (S k) env ps g (body t)=report (bare k t).
Proof.
  induction k as [|k ih] in t|-*;destruct t;intro sc.
  - cbn in sc;lia.
  - unfold bare. rewrite BottomView.lambda. split;reflexivity.
  - destruct (@tick t1 t2 sc) as (v & _ & _ & run). rewrite run.
    destruct t1;split;reflexivity.
  - cbn in sc;lia.
  - unfold bare. rewrite BottomView.lambda. split;reflexivity.
  - destruct (@tick t1 t2 sc) as (v & ok & next & run). rewrite run.
    unfold bare. cbn [Batch.reduce]. rewrite next. exact (ih v ok).
Qed.

Definition site t:=Twins.env (Twins.lam (body t)).
Definition observe k t:=Semantics.probe (Rewrite.uniform k) (site t) [Twins.c].
Definition decode r :=
  match r with Accept z=>Some (Probe.Pause true z []) | _=>None end.

Lemma instrument k t : parse (bare k t)=None ->
  observe k t=decode (report (bare k t)).
Proof.
  intro blocked.
  assert (eq:Rewrite.guide (Rewrite.uniform k) (site t)=Twins.env (Twins.lam (bare k t))) by now destruct k.
  unfold observe,Semantics.probe,Peel.Refine.run. change (Probe.run (Rewrite.guide (Rewrite.uniform k) (site t)) [Twins.c]=decode (report (bare k t))).
  rewrite eq. clear eq. revert blocked. generalize (bare k t). intros z no.
  assert (read_z:read (Twins.env (Twins.lam z)) Twins.z=None).
  { change (option_map Forward (parse z)=None). now rewrite no. }
  assert (price:CostTable.plan (CostTable.table (Twins.env (Twins.lam z))) [Twins.c]=(1%N,[Twins.z])).
  { unfold Twins.env. cbn [CostTable.table entry decl_name].
    change (decl_name (entry exposed Twins.z [] Twins.ty (Twins.lam z))) with Twins.z.
    change (read [entry exposed Twins.z [] Twins.ty (Twins.lam z)] Twins.z)
      with (option_map Forward (parse z)). rewrite no. reflexivity. }
  unfold Probe.run. rewrite price.
  change (Probe.inspect (Twins.env (Twins.lam z)) [Twins.z] true true=decode (report z)).
  unfold Probe.inspect,Observe.inspect. rewrite read_z.
  change (option_map (fun y=>Probe.Pause true y []) (if Suspend.frozen z then Some z else None)=decode (report z)).
  unfold report. now destruct (Suspend.frozen z).
Qed.

Theorem exact k t env ps g : Arrows.scoped 0 t ->
  observe k t=decode (whnf (S k) env ps g (body t)).
Proof.
  intro sc. destruct (@simulate k t env ps g sc) as [no eq].
  assert (pg:program g (body t)) by (exists 0,bottom,t;split;[intros i lt;lia|auto]).
  rewrite (@public_core env ps g (S k) _ pg (BottomRawInfer.support _ _)).
  now rewrite eq,instrument.
Qed.

Theorem output k t env ps g y : Arrows.scoped 0 t ->
  (observe k t=Some (Probe.Pause true y []) <-> whnf (S k) env ps g (body t)=Accept y).
Proof.
  intro sc. rewrite (@exact k t env ps g sc).
  destruct (whnf _ _ _ _ _);cbn [decode];split;congruence.
Qed.

Definition seen t:=exists k o,observe k t=Some o.

Theorem halting t : Arrows.scoped 0 t -> (seen t <-> wh_halts (forget t)).
Proof.
  intro sc. rewrite <-(PolicyTrace.reaches bottom).
  assert (pg:program empty_context (body t)) by (exists 0,bottom,t;split;[intros i lt;lia|auto]).
  split.
  - intros (k & o & hit). rewrite (@exact k t [] [] empty_context sc) in hit.
    rewrite (@public_core [] [] empty_context (S k) _ pg (BottomRawInfer.support _ _)) in hit.
    destruct (core _ _ _ _ _) as [y| |] eqn:eq;try discriminate.
    exists y. exact (PolicyImage.sound pg eq).
  - intros (y & path).
    destruct (@PolicyImage.complete [] [] empty_context _ _ pg path) as ([|k] & lb & eq);[lia|].
    exists k,(Probe.Pause true y []). apply (@output k t [] [] empty_context y sc).
    now rewrite (@public_core [] [] empty_context (S k) _ pg (BottomRawInfer.support _ _)).
Qed.

Theorem diverges t : Arrows.scoped 0 t ->
  ((forall k,observe k t=None) <-> ~wh_halts (forget t)).
Proof.
  intro sc. rewrite <-(@halting t sc). split.
  - intros all (k & o & hit). now rewrite all in hit.
  - intros never k. destruct (observe k t) as [o|] eqn:eq;[|reflexivity].
    exfalso. apply never. now exists k,o.
Qed.

Print Assumptions guard.
Print Assumptions spine.
Print Assumptions tick.
Print Assumptions simulate.
Print Assumptions instrument.
Print Assumptions exact.
Print Assumptions output.
Print Assumptions halting.
Print Assumptions diverges.
