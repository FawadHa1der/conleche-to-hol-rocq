(** The successful ordinary constructor-field walk supplies telescope
    accessibility. The input is the actual nestFields run, typed/scoped
    crest reading and field level bound; no field accessibility premise
    or constructor model witness is accepted from the caller. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc
  HoleMono HoleAcc TupleTower TeleAcc FieldWalkFacts.
Import ListNotations.
Unset Implicit Arguments.
Module FlatTelescopeAccessibility.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module FA := FlatPositivityAcc.
Module TA := TelescopeAccessibility.
Module TT := TupleTowers.
Fixpoint readFields dep ads := match ads with []=>[] | a::ads=>readAt dep a::readFields(S dep)ads end.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Fixpoint walkBounds w dep nds j : (nat -> V) -> V := match nds,j with
  | nd::_,0=>FA.fieldBound C M H cval env phi w (readAt dep nd)
  | _::nds,S j=>walkBounds w (S dep) nds j
  | [],_=>fun _=>P.empty C M end.
Lemma teleAccP_reindex : forall fs w af af' l l' q r,
  (forall i rho,af(l+i)rho=af'(l'+i)rho) ->
  TA.TeleAccP C M H cval env phi w af l q r fs -> TA.TeleAccP C M H cval env phi w af' l' q r fs.
Proof.
  induction fs as [|f fs ih]; intros w af af' l l' q r he ht; [exact I|].
  destruct ht as [ha [hs [hd ht]]]; split.
  - eapply FA.acc_bound_congr; [|exact ha]; intro rho; specialize(he 0 rho); rewrite !Nat.add_0_r in he; exact he.
  - split.
    + intros rho rho0 hr hw; specialize(he 0 rho); rewrite !Nat.add_0_r in he; rewrite <- he; exact(hs rho rho0 hr hw).
    + split; [exact hd|eapply ih; [|exact ht]].
      intros i rho; replace(S l+i)with(l+S i)by lia; replace(S l'+i)with(l'+S i)by lia; apply he.
Qed.
Definition FieldsBoundOn w (r : @HM.FrameRel V) fs := forall rho rho0, r rho rho0 -> w<>0 ->
  TT.BoundS C M w (TT.teleOfFields C M H cval env phi rho fs).
Lemma fieldsBoundOn_tail : forall w r f fs, FieldsBoundOn w r(f::fs) ->
  FieldsBoundOn w (HA.underBoth C M H cval env phi r f) fs.
Proof.
  intros w r f fs hb s s0 [x [rho [rho0 [-> [-> [hr [hx hx0]]]]]]] hw.
  exact (proj2(hb rho rho0 hr hw)x hx).
Qed.
Lemma graded_pi_domain : forall dep r a b, GradedOn cval env phi r dep(EForall a b) -> GradedOn cval env phi r dep a.
Proof.
  intros dep r a b hg rho rho' hr; destruct(hg rho rho' hr)as[[hw ht][hw' ht']].
  unfold TypeAt,readAt in *; cbn [closeN WellDenoted] in hw,hw'; split; split; tauto.
Qed.
Context (OccChoice : P.Meta(V -> @HA.Occ V)).
Theorem fieldsD_accessible : forall ops ctx prog,
  WhnfTypeReading cval env phi ops -> forall n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest ->
  hiAt ctx(length prog)<=dep -> Scoped dep e -> forall w q r,
  FA.AccHoleFrame ctx prog dep q r -> GradedOn cval env phi r dep e ->
  (w<>0 -> HA.PtFreeOn C M H q r) -> FieldsBoundOn w r(readFields dep ads) ->
  TA.TeleAccP C M H cval env phi w (walkBounds w dep nds) 0 q r(readFields dep ads).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd; induction hd; intros hdepth hscope w q r hframe hgrade hfree hbound; [exact I|].
  assert (ha : Scoped dep a) by (destruct hscope; unfold Scoped; simpl in *; lia).
  assert (hga : GradedOn cval env phi r dep a) by (eapply graded_pi_domain; exact hgrade).
  destruct (FA.flatD_accessible C M H cval env phi OccChoice ops ctx prog hwh dep 0 a kind nf H0 hdepth ha w q r hframe hga hfree) as [hacc hpt].
  cbn [readFields TA.TeleAccP walkBounds]; split; [exact hacc|split].
  - intros rho rho0 hr; apply (FA.fieldBound_small C M H).
  - split.
    + intros rho rho0 hr hw; exact(proj1(hbound rho rho0 hr hw)).
    + pose proof (IHhd ltac:(lia) (scoped_open_body dep a b hscope) w (HA.shiftQ q)
        (HA.underBoth C M H cval env phi r(readAt dep a))
        (FA.accHoleFrame_under C M H cval env phi ctx prog dep q r(readAt dep a)hdepth hframe)
        (FA.graded_pi_underBoth C M H cval env phi dep r a b hscope hgrade)
        (fun hw=>HA.ptFree_underBoth C M H cval env phi q r(readAt dep a)(hfree hw))
        (fieldsBoundOn_tail w r(readAt dep a)(readFields(S dep)ads)hbound)) as ht.
      eapply teleAccP_reindex; [|exact ht]; intros i rho; simpl; reflexivity.
Qed.
Theorem nestFields_flat_accessible : forall ops ctx prog n fuel base j e st kinds nds rest st',
  WhnfTypeReading cval env phi ops ->
  nestFields(nestPos ops env ctx fuel)prog base n j e st=ret(kinds,(nds,(rest,st'))) ->
  forallb kindFlat kinds=true -> hiAt ctx(length prog)<=base+j -> Scoped(base+j)e ->
  exists ads, FieldsD ops env ctx prog n(base+j)e kinds ads nds rest /\
  forall w q r, FA.AccHoleFrame ctx prog(base+j)q r -> GradedOn cval env phi r(base+j)e ->
  (w<>0 -> HA.PtFreeOn C M H q r) -> FieldsBoundOn w r(readFields(base+j)ads) ->
  TA.TeleAccP C M H cval env phi w(walkBounds w(base+j)nds)0 q r(readFields(base+j)ads).
Proof.
  intros ops ctx prog n fuel base j e st kinds nds rest st' hwh hr hk hdepth hs.
  destruct(nestFields_flat_deriv ops env ctx prog n fuel base j e st kinds nds rest st' hr hk)as[ads hd].
  exists ads; split; [exact hd|intros w q r hframe hg hp hb].
  eapply fieldsD_accessible; eauto.
Qed.
End Derived.
End FlatTelescopeAccessibility.
Print Assumptions FlatTelescopeAccessibility.nestFields_flat_accessible.
