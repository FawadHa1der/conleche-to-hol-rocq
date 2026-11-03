(** Transport the executed field walk onto the normal-form fields retained
    by the actual installer. Relation transport is pointwise and needs no
    function/proposition extensionality axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc
  HoleMono HoleAcc TupleTower TeleAcc FieldWalkFacts FlatTeleAcc FlatReading.
Import ListNotations.
Unset Implicit Arguments.
Module NormalTelescopeAccessibility.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module FA := FlatPositivityAcc.
Module TA := TelescopeAccessibility.
Module FT := FlatTelescopeAccessibility.
Module FR := FlatPositivityReading.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y" := (P.mem C x y)(at level 50).
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Definition RelSub (r r' : @HM.FrameRel V) := forall rho rho',r rho rho' -> r' rho rho'.
Lemma underBoth_sub : forall r r' f,RelSub r r' ->
  RelSub(HA.underBoth C M H cval env phi r f)(HA.underBoth C M H cval env phi r' f).
Proof. intros r r' f hr s s' [x [rho [rho' [-> [-> [h [hx hx']]]]]]]; exists x,rho,rho'; repeat split; auto. Qed.
Lemma teleAccP_restrict : forall fs w af l q r r',RelSub r' r ->
  TA.TeleAccP C M H cval env phi w af l q r fs -> TA.TeleAccP C M H cval env phi w af l q r' fs.
Proof.
  induction fs as[|f fs ih]; intros w af l q r r' hr ht; [exact I|].
  destruct ht as[ha[hs[hd ht]]]; split.
  - intros rho rho0 hh x hxw hx; destruct(ha rho rho0(hr _ _ hh)x hxw hx)as[b[g[hb[hg hp]]]]; exists b,g; split; [exact hb|split;[exact hg|]].
    intros rho' hh' hs'; exact(hp rho'(hr _ _ hh')hs').
  - split;[intros rho rho0 hh; exact(hs rho rho0(hr _ _ hh))|split].
    + intros rho rho0 hh; exact(hd rho rho0(hr _ _ hh)).
    + eapply ih; [apply underBoth_sub; exact hr|exact ht].
Qed.
Definition FieldEqOn (r : @HM.FrameRel V) f g := forall rho rho',r rho rho' ->
  interp cval env phi rho f=interp cval env phi rho g /\ interp cval env phi rho' f=interp cval env phi rho' g.
Fixpoint FieldsEqOn r fs gs : Prop := match fs,gs with
  | [],[]=>True
  | f::fs,g::gs=>FieldEqOn r f g /\ FieldsEqOn(HA.underBoth C M H cval env phi r f)fs gs
  | _,_=>False end.
Lemma underBoth_fieldEq : forall r f g,FieldEqOn r f g ->
  RelSub(HA.underBoth C M H cval env phi r g)(HA.underBoth C M H cval env phi r f).
Proof.
  intros r f g he s s'[x[rho[rho'[-> [-> [hr[hx hx']]]]]]]; destruct(he rho rho' hr)as[h h']; exists x,rho,rho'; repeat split; auto.
  - change(x ∈ interp cval env phi rho f); rewrite h; exact hx.
  - change(x ∈ interp cval env phi rho' f); rewrite h'; exact hx'.
Qed.
Theorem teleAccP_fieldsEq : forall fs gs r,FieldsEqOn r fs gs -> forall w af l q,
  TA.TeleAccP C M H cval env phi w af l q r fs -> TA.TeleAccP C M H cval env phi w af l q r gs.
Proof.
  induction fs as[|f fs ih]; intros[|g gs]r he w af l q ht; simpl in he; try contradiction; [exact I|].
  destruct he as[he hefs],ht as[ha[hs[hd ht]]]; split.
  - intros rho rho0 hr x hxw hx; destruct(he rho rho0 hr)as[h h0].
    assert(hxf : x ∈ interp cval env phi rho f)by(rewrite h; exact hx).
    destruct(ha rho rho0 hr x hxw hxf)as[b[sg[hb[hg hp]]]]; exists b,sg; split;[exact hb|split;[exact hg|]].
    intros rho' hr' held; change(x ∈ interp cval env phi rho' g); rewrite <-(proj2(he rho rho' hr')); exact(hp rho' hr' held).
  - split;[exact hs|split].
    + intros rho rho0 hr; change(HA.SmallAt C M w(interp cval env phi rho g)); rewrite <-(proj1(he rho rho0 hr)); exact(hd rho rho0 hr).
    + eapply teleAccP_restrict; [apply underBoth_fieldEq; exact he|].
      exact(ih gs _ hefs w af(S l)(HA.shiftQ q)ht).
Qed.
Theorem fieldsEq_fits : forall fs gs r,FieldsEqOn r fs gs -> forall rho,r rho rho -> forall xs,
  (HM.SpineFit cval env phi rho fs xs <-> HM.SpineFit cval env phi rho gs xs).
Proof.
  induction fs as[|f fs ih]; intros[|g gs]r he rho hr[|x xs]; simpl in *; try contradiction; try tauto.
  destruct he as[he hefs]; pose proof(proj1(he rho rho hr))as heq; split;intros[hx hxs].
  - split;[rewrite <-heq;exact hx|apply(proj1(ih gs _ hefs(push x rho)ltac:(exists x,rho,rho; repeat split;auto)xs));exact hxs].
  - assert(hxf : x ∈ interp cval env phi rho f)by(rewrite heq;exact hx).
    split;[exact hxf|apply(proj2(ih gs _ hefs(push x rho)ltac:(exists x,rho,rho; repeat split;auto)xs));exact hxs].
Qed.
Theorem fieldsD_reading : forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest ->
  Scoped dep e -> forall r,GradedOn cval env phi r dep e ->
  FieldsEqOn r(FT.readFields dep ads)(FT.readFields dep nds).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd; induction hd;intros hs r hg;[exact I|].
  split.
  - intros rho rho' hr; eapply(FR.flatD_reading C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0).
    + destruct hs;unfold Scoped;simpl in *;lia.
    + eapply FT.graded_pi_domain;exact hg.
    + exact hr.
  - apply IHhd;[exact(scoped_open_body dep a b hs)|].
    exact(FA.graded_pi_underBoth C M H cval env phi dep r a b hs hg).
Qed.
Context(OccChoice : P.Meta(V -> @HA.Occ V)).
Theorem fieldsD_normal_accessible : forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest ->
  hiAt ctx(length prog)<=dep -> Scoped dep e -> forall w q r,
  FA.AccHoleFrame ctx prog dep q r -> GradedOn cval env phi r dep e ->
  (w<>0 -> HA.PtFreeOn C M H q r) -> FT.FieldsBoundOn C M H cval env phi w r(FT.readFields dep ads) ->
  TA.TeleAccP C M H cval env phi w(FT.walkBounds C M H cval env phi w dep nds)0 q r(FT.readFields dep nds).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd hdepth hs w q r hframe hg hp hb.
  eapply teleAccP_fieldsEq;[exact(fieldsD_reading ops ctx prog hwh n dep e kinds ads nds rest hd hs r hg)|].
  eapply(FT.fieldsD_accessible C M H cval env phi OccChoice);eauto.
Qed.
End Derived.
End NormalTelescopeAccessibility.
Print Assumptions NormalTelescopeAccessibility.fieldsD_normal_accessible.
