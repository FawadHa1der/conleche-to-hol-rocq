(** The semantic cases of positivity, following
    Semantics/Inductives/HoleMono.lean. Expressions here are closed readings:
    source free variables must first pass through OpenTyping.readAt. The
    syntactic no-occurrence bridge below performs precisely that conversion.
    In particular, no proof uses the legacy interpretation of EFVar as pt. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockPositivity OpenSyntaxFacts OpenTyping.
Import ListNotations.
Unset Implicit Arguments.
Module HoleMonotonicity.
Definition shiftHole (p : nat -> Prop) i := match i with 0 => False | S j => p j end.
Fixpoint NoBVar (p : nat -> Prop) e : Prop := match e with
  | EBVar i => ~ p i | EFVar _ _ => False
  | EApp a b => NoBVar p a /\ NoBVar p b
  | ELam a b | EForall a b => NoBVar p a /\ NoBVar (shiftHole p) b
  | ELet a b c => NoBVar p a /\ NoBVar p b /\ NoBVar (shiftHole p) c
  | EProj _ _ e => NoBVar p e | _ => True end.
Section Reading.
Context {V : Type} `{ST : SetTheory V}.
Definition SubsetV (a b : V) := forall x, x ∈ˢ a -> x ∈ˢ b.
Definition FrameRel := (nat -> V) -> (nat -> V) -> Prop.
Definition AgreeOff (p : nat -> Prop) (rho rho' : nat -> V) := forall i, ~ p i -> rho i = rho' i.
Definition AgreesOff (r : FrameRel) p := forall rho rho', r rho rho' -> AgreeOff p rho rho'.
Lemma agreeOff_push : forall p rho rho' x,
  AgreeOff p rho rho' -> AgreeOff (shiftHole p) (push x rho) (push x rho').
Proof. intros p rho rho' x h [|i] hi; simpl; [reflexivity|apply h; exact hi]. Qed.
Lemma piV_subset_mono : forall a b d,
  (forall x, x ∈ˢ a -> SubsetV (b x) (d x)) ->
  (forall x, x ∈ˢ a -> IsTy (b x)) ->
  (forall x, x ∈ˢ a -> IsTy (d x)) -> SubsetV (piV a b) (piV a d).
Proof.
  intros a b d hsub hb hd f hf.
  rewrite <- (@lamV_eta V ST a f b hf hb).
  apply lamV_mem; [intros x hx; apply hsub; [exact hx|eapply app_mem_piV; eauto]|exact hd].
Qed.
Variable (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Definition MonoOn (r : FrameRel) e := forall rho rho', r rho rho' ->
  SubsetV (interp cval env phi rho e) (interp cval env phi rho' e).
Definition ConstOn (r : FrameRel) e := forall rho rho', r rho rho' ->
  interp cval env phi rho e = interp cval env phi rho' e.
Definition under (r : FrameRel) a : FrameRel := fun s s' =>
  exists x rho rho', s = push x rho /\ s' = push x rho' /\ r rho rho' /\ x ∈ˢ interp cval env phi rho a.
Fixpoint underTele r fs : FrameRel := match fs with [] => r | a::fs => underTele (under r a) fs end.
Lemma AgreesOff_under : forall r p a, AgreesOff r p -> AgreesOff (under r a) (shiftHole p).
Proof. intros r p a h s s' [x [rho [rho' [-> [-> [hr _]]]]]]; apply agreeOff_push; exact (h rho rho' hr). Qed.
Lemma interp_noBVar : forall e p rho rho', NoBVar p e -> AgreeOff p rho rho' ->
  interp cval env phi rho e = interp cval env phi rho' e.
Proof.
  induction e; intros p rho rho' he hr; simpl in *; try reflexivity; try contradiction.
  - apply hr; exact he.
  - destruct he as [ha hb]; rewrite (IHe1 _ _ _ ha hr), (IHe2 _ _ _ hb hr); reflexivity.
  - destruct he as [ha hb]; rewrite (IHe1 _ _ _ ha hr); apply lamV_congr.
    intros x hx; eapply IHe2; [exact hb|apply agreeOff_push; exact hr].
  - destruct he as [ha hb]; rewrite (IHe1 _ _ _ ha hr); apply piV_congr.
    intros x hx; eapply IHe2; [exact hb|apply agreeOff_push; exact hr].
  - destruct he as [ha [hv hb]]; rewrite (IHe2 _ _ _ hv hr); eapply IHe3; [exact hb|apply agreeOff_push; exact hr].
  - rewrite (IHe _ _ _ he hr); reflexivity.
Qed.
Lemma constOn_noBVar : forall r p e, AgreesOff r p -> NoBVar p e -> ConstOn r e.
Proof. intros r p e hr he rho rho' h; apply (interp_noBVar e p rho rho' he (hr rho rho' h)). Qed.
Lemma constOn_mono : forall r e, ConstOn r e -> MonoOn r e.
Proof. intros r e h rho rho' hr; rewrite (h rho rho' hr); intros x hx; exact hx. Qed.
Lemma monoOn_eqOn : forall r (q : (nat -> V) -> Prop) a b,
  (forall rho rho', r rho rho' -> q rho /\ q rho') ->
  (forall rho, q rho -> interp cval env phi rho a = interp cval env phi rho b) ->
  MonoOn r b -> MonoOn r a.
Proof.
  intros r q a b hdom he hb rho rho' hr; destruct (hdom rho rho' hr) as [hq hq'].
  rewrite (he rho hq),(he rho' hq'); apply hb; exact hr.
Qed.
Definition FibTyOn (r : FrameRel) a b := forall rho rho', r rho rho' ->
  (forall x, x ∈ˢ interp cval env phi rho a -> IsTy (interp cval env phi (push x rho) b)) /\
  (forall x, x ∈ˢ interp cval env phi rho' a -> IsTy (interp cval env phi (push x rho') b)).
Theorem monoOn_pi : forall r a b, ConstOn r a -> MonoOn (under r a) b ->
  FibTyOn r a b -> MonoOn r (EForall a b).
Proof.
  intros r a b ha hb ht rho rho' hr; simpl.
  rewrite <- (ha rho rho' hr); apply piV_subset_mono.
  - intros x hx; apply hb; exists x,rho,rho'; auto.
  - exact (proj1 (ht rho rho' hr)).
  - intros x hx; apply (proj2 (ht rho rho' hr)); rewrite <- (ha rho rho' hr); exact hx.
Qed.
Definition HoleOn (r : FrameRel) h n := forall rho rho', r rho rho' -> forall vs,
  length vs = n -> SubsetV (SpineModel.apps (rho h) vs) (SpineModel.apps (rho' h) vs).
Lemma holeOn_under : forall r h n a, HoleOn r h n -> HoleOn (under r a) (S h) n.
Proof. intros r h n a hh s s' [x [rho [rho' [-> [-> [hr _]]]]]] vs hn; apply hh; assumption. Qed.
Theorem monoOn_holeApp : forall r h es, HoleOn r h (length es) ->
  Forall (ConstOn r) es -> MonoOn r (mkAppN (EBVar h) es).
Proof.
  intros r h es hh he rho rho' hr; rewrite !SpineModel.interp_apps; simpl.
  assert (hm : map (interp cval env phi rho) es = map (interp cval env phi rho') es).
  { apply map_ext_in; intros e hin; rewrite Forall_forall in he; exact (he e hin rho rho' hr). }
  rewrite hm; apply hh; [exact hr|apply length_map].
Qed.
Fixpoint SpineFit rho fs vs : Prop := match fs,vs with
  | [],[] => True
  | f::fs,v::vs => v ∈ˢ interp cval env phi rho f /\ SpineFit (push v rho) fs vs
  | _,_ => False end.
Fixpoint consList (vs : list V) rho := match vs with [] => rho | v::vs => consList vs (push v rho) end.
Fixpoint TeleMonoOn r fs : Prop := match fs with
  | [] => True | f::fs => MonoOn r f /\ TeleMonoOn (under r f) fs end.
Lemma underTele_consList : forall fs r rho rho' vs,
  r rho rho' -> SpineFit rho fs vs -> underTele r fs (consList vs rho) (consList vs rho').
Proof.
  induction fs as [|f fs IH]; intros r rho rho' [|v vs] hr hs; simpl in *; try contradiction; [exact hr|].
  destruct hs as [hv hs]; eapply IH; [|exact hs]; exists v,rho,rho'; auto.
Qed.
Theorem spineFit_mono : forall fs r, TeleMonoOn r fs -> forall rho rho' vs,
  r rho rho' -> SpineFit rho fs vs -> SpineFit rho' fs vs.
Proof.
  induction fs as [|f fs IH]; intros r ht rho rho' [|v vs] hr hs; simpl in *; try contradiction; [exact I|].
  destruct ht as [hf ht], hs as [hv hs]; split; [exact (hf rho rho' hr v hv)|].
  eapply IH; [exact ht| |exact hs]; exists v,rho,rho'; auto.
Qed.
End Reading.

(** A successful source no-occurrence guard supplies the no-hole premise
    on the real closed reading. Bound-variable and free-variable bounds are
    explicit, so truncated subtraction cannot alias an out-of-scope hole. *)
Lemma closeN_noBVar : forall e names lo hi d k p,
  BlockPositivity.fvarRange e <= d -> BlockPositivity.bvarBound e <= k ->
  BlockPositivity.nestOcc names lo hi e = false ->
  (forall i, i < k -> ~ p i) ->
  (forall i, i < d -> ~ (lo <= i /\ i < hi) -> ~ p (k+(d-1-i))) ->
  NoBVar p (closeN d k e).
Proof.
  induction e; intros names lo hi d k p hf hb ho hbound hfree; simpl in *; try exact I.
  - apply hbound; lia.
  - apply hfree; [lia|]. intro hinside; destruct hinside as [hlo hhi].
    assert (ha : (lo <=? n) = true) by (apply Nat.leb_le; exact hlo).
    assert (hb' : (n <? hi) = true) by (apply Nat.ltb_lt; exact hhi).
    rewrite ha,hb' in ho; discriminate.
  - apply orb_false_iff in ho as [ha hb']; split; [eapply IHe1|eapply IHe2]; eauto; lia.
  - apply orb_false_iff in ho as [ha hb']; split.
    + eapply IHe1; eauto; lia.
    + eapply IHe2; [lia|lia|exact hb'| |].
      * intros [|i] hi'; simpl; [tauto|apply hbound; lia].
      * intros i hi' hout; simpl; apply hfree; assumption.
  - apply orb_false_iff in ho as [ha hb']; split.
    + eapply IHe1; eauto; lia.
    + eapply IHe2; [lia|lia|exact hb'| |].
      * intros [|i] hi'; simpl; [tauto|apply hbound; lia].
      * intros i hi' hout; simpl; apply hfree; assumption.
  - apply orb_false_iff in ho as [hab hc]; apply orb_false_iff in hab as [ha hb'].
    split; [eapply IHe1; eauto; lia|split; [eapply IHe2; eauto; lia|]].
    eapply IHe3; [lia|lia|exact hc| |].
    + intros [|i] hi'; simpl; [tauto|apply hbound; lia].
    + intros i hi' hout; simpl; apply hfree; assumption.
  - eapply IHe; eauto.
Qed.
Definition closedHoles d lo hi j := j < d /\ lo <= d-1-j /\ d-1-j < hi.
Theorem readAt_noBVar : forall e names lo hi d,
  BlockPositivity.fvarRange e <= d -> BlockPositivity.bvarBound e = 0 ->
  BlockPositivity.nestOcc names lo hi e = false ->
  NoBVar (closedHoles d lo hi) (OpenTyping.readAt d e).
Proof.
  intros e names lo hi d hf hb ho; unfold OpenTyping.readAt; eapply closeN_noBVar; eauto.
  - lia.
  - intros i hi'; lia.
  - intros i hi' hout; unfold closedHoles; simpl; intros [_ [hlo hhi]].
    apply hout; split; lia.
Qed.
End HoleMonotonicity.
Print Assumptions HoleMonotonicity.monoOn_pi.
Print Assumptions HoleMonotonicity.spineFit_mono.
Print Assumptions HoleMonotonicity.readAt_noBVar.
