(** Positivity output bounds do not read holes, nor any slot absent from
    that output. This is the bound-invariance premise used with the source
    U4 guard when constructing a uniform constructor telescope bound. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc HoleMono HoleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module PositivityBoundInvariant.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module FA := FlatPositivityAcc.
Lemma noBVar_mono : forall e p q, (forall i,q i->p i) -> HM.NoBVar p e -> HM.NoBVar q e.
Proof.
  induction e; intros p q hp hn; simpl in *; try tauto.
  - intro hq; apply hn; apply hp; exact hq.
  - split; [eapply IHe1; [exact hp|exact (proj1 hn)]|eapply IHe2; [exact hp|exact (proj2 hn)]].
  - destruct hn as [ha hb]; split; [eapply IHe1; eauto|eapply IHe2; [|exact hb]].
    intros [|i] hi; [contradiction|apply hp; exact hi].
  - destruct hn as [ha hb]; split; [eapply IHe1; eauto|eapply IHe2; [|exact hb]].
    intros [|i] hi; [contradiction|apply hp; exact hi].
  - destruct hn as [ha [hb hc]]; split; [eapply IHe1; eauto|split; [eapply IHe2; eauto|eapply IHe3; [|exact hc]]].
    intros [|i] hi; [contradiction|apply hp; exact hi].
  - eapply IHe; eauto.
Qed.
Lemma noBVar_or : forall e p q, HM.NoBVar p e -> HM.NoBVar q e -> HM.NoBVar (fun i=>p i\/q i) e.
Proof.
  induction e; intros p q hp hq; simpl in *; try tauto.
  - split; [apply IHe1|apply IHe2]; tauto.
  - split; [apply IHe1; tauto|].
    eapply noBVar_mono; [|apply IHe2; [exact (proj2 hp)|exact (proj2 hq)]].
    intros [|i] hi; [contradiction|exact hi].
  - split; [apply IHe1; tauto|].
    eapply noBVar_mono; [|apply IHe2; [exact (proj2 hp)|exact (proj2 hq)]].
    intros [|i] hi; [contradiction|exact hi].
  - split; [apply IHe1; tauto|split; [apply IHe2; tauto|]].
    eapply noBVar_mono; [|apply IHe3; [exact (proj2(proj2 hp))|exact (proj2(proj2 hq))]].
    intros [|i] hi; [contradiction|exact hi].
  - apply IHe; assumption.
Qed.
Fixpoint BoundNoBVar p e : Prop := match e with
  | EForall a b => HM.NoBVar p a /\ BoundNoBVar (HM.shiftHole p) b
  | _ => True end.
Lemma boundNoBVar_mono : forall e p q, (forall i,q i->p i) -> BoundNoBVar p e -> BoundNoBVar q e.
Proof.
  induction e; intros p q hp he; simpl in *; try exact I.
  split; [eapply noBVar_mono; [exact hp|exact (proj1 he)]|eapply IHe2; [|exact (proj2 he)]].
  intros [|i] hi; [contradiction|apply hp; exact hi].
Qed.
Lemma boundNoBVar_of_noBVar : forall e p, HM.NoBVar p e -> BoundNoBVar p e.
Proof. induction e; intros p he; simpl in *; try exact I; split; [exact (proj1 he)|apply IHe2; exact (proj2 he)]. Qed.
Lemma boundNoBVar_or : forall e p q, BoundNoBVar p e -> BoundNoBVar q e -> BoundNoBVar(fun i=>p i\/q i)e.
Proof.
  induction e; intros p q hp hq; simpl in *; try exact I; split.
  - apply noBVar_or; tauto.
  - eapply boundNoBVar_mono; [|apply IHe2; [exact (proj2 hp)|exact (proj2 hq)]].
    intros [|i] hi; [contradiction|exact hi].
Qed.
Lemma boundNoBVar_apps : forall es f p, (forall a b,f<>EForall a b) -> BoundNoBVar p (mkAppN f es).
Proof.
  induction es; intros f p hf; simpl; [destruct f; try exact I; exfalso; eapply hf; reflexivity|].
  apply IHes; discriminate.
Qed.
Section Reading.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Theorem fieldBound_invariant : forall e p, BoundNoBVar p e -> forall w rho rho',
  HM.AgreeOff p rho rho' -> FA.fieldBound C M H cval env phi w e rho=FA.fieldBound C M H cval env phi w e rho'.
Proof.
  induction e; intros p he w rho rho' hr; simpl in *; try reflexivity.
  destruct he as [ha hb]; unfold HA.piBound.
  assert (he : interp cval env phi rho e1=interp cval env phi rho' e1) by (apply (HM.interp_noBVar cval env phi e1 p rho rho' ha hr)).
  unfold ST in he; rewrite he; destruct (P.decide M (HA.SmallAt C M w (interp cval env phi rho' e1))); [|reflexivity].
  apply (P.sigmaPairs_congr H); intros x hx; apply (IHe2 _ hb); apply HM.agreeOff_push; exact hr.
Qed.
Theorem flatD_boundNoBVar : forall ops ctx prog, WhnfTypeReading cval env phi ops ->
  forall d kb e kind nf, FlatD ops env ctx prog d kb e kind nf -> Scoped d e ->
  BoundNoBVar (HM.closedHoles d (ctxNumParams ctx) (hiAt ctx(length prog))) (readAt d nf).
Proof.
  intros ops ctx prog hwh d kb e kind nf hd; induction hd; intros hs.
  - apply boundNoBVar_of_noBVar; destruct (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx(length prog)) e) eqn:ho.
    + destruct (proj1(hwh dep e w hs H0)) as [hf hb]; apply HM.readAt_noBVar with (names:=ctxNames ctx); assumption.
    + destruct hs as [hf hb]; apply HM.readAt_noBVar with (names:=ctxNames ctx); assumption.
  - pose proof (proj1(hwh dep e (EForall a b) hs H0)) as hscope.
    pose proof (scoped_open_body dep a b hscope) as hopen.
    pose proof (FA.flatD_normal_scoped C M H cval env phi ops ctx prog hwh _ _ _ _ _ hd hopen) as hnfs.
    specialize (IHhd hopen); unfold readAt; cbn [closeN BoundNoBVar].
    split.
    + apply HM.readAt_noBVar with (names:=ctxNames ctx); [destruct hscope; simpl in *; lia|destruct hscope; simpl in *; lia|exact H2].
    + rewrite (closeN_abstract1 nf dep 0 (proj1 hnfs)); eapply boundNoBVar_mono; [|exact IHhd].
      intros [|i] hi; [contradiction|unfold HM.closedHoles,HM.shiftHole in *; simpl in *; lia].
  - rewrite readAt_appFn,H2; simpl; apply boundNoBVar_apps; discriminate.
Qed.
Theorem flatD_bound_invariant : forall ops ctx prog, WhnfTypeReading cval env phi ops ->
  forall d kb e kind nf, FlatD ops env ctx prog d kb e kind nf -> Scoped d e ->
  forall ignored, HM.NoBVar ignored(readAt d nf) -> forall w rho rho',
  HM.AgreeOff(fun i=>HM.closedHoles d(ctxNumParams ctx)(hiAt ctx(length prog))i\/ignored i)rho rho' ->
  FA.fieldBound C M H cval env phi w (readAt d nf)rho=FA.fieldBound C M H cval env phi w (readAt d nf)rho'.
Proof.
  intros ops ctx prog hwh d kb e kind nf hd hs ignored hignore w rho rho' hr.
  apply (fieldBound_invariant _ _ (boundNoBVar_or _ _ _ (flatD_boundNoBVar ops ctx prog hwh d kb e kind nf hd hs)
    (boundNoBVar_of_noBVar _ _ hignore))); exact hr.
Qed.
End Reading.
End PositivityBoundInvariant.
Print Assumptions PositivityBoundInvariant.flatD_bound_invariant.
