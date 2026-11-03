(** Accessibility in the holes, Semantics/Inductives/HoleAcc.lean.
    OccChoice is explicit classical choice on occurrence-support functions;
    it is metatheory, not a new primitive set law or an implicit extension
    of P.Meta V. It is needed only by dependent-product support assembly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Sigma Syntax Denotes Semantics SpineModel HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module HoleAccessibility.
Module HM := HoleMonotonicity.
Module F := Families.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Definition Occ := (nat*(list V*V))%type.
Definition Holds (rho : nat -> V) (o : Occ) := snd (snd o) ∈ SpineModel.apps (rho (fst o)) (fst (snd o)).
Definition Adm (q : nat -> nat -> Prop) (o : Occ) := q (fst o) (length (fst (snd o))).
Definition SmallAt w (x : V) := w <> 0 -> x ∈ P.tg C M w.
Definition shiftQ (q : nat -> nat -> Prop) i n := match i with 0 => False | S i => q i n end.
Definition down (o : Occ) : Occ := (Nat.pred (fst o),snd o).
Lemma holds_push_down : forall rho x o, fst o <> 0 -> (Holds (push x rho) o <-> Holds rho (down o)).
Proof. intros rho x [[|i] [vs y]] hn; [contradiction|reflexivity]. Qed.
Lemma adm_shift_down : forall q o, Adm (shiftQ q) o -> fst o <> 0 /\ Adm q (down o).
Proof. intros q [[|i] [vs y]] h; simpl in *; [contradiction|split; [discriminate|exact h]]. Qed.
Lemma small_pt : forall w, SmallAt w Pt.
Proof.
  intros w hw; eapply (P.tg_pt_mem M H); [apply (P.tg_positive M H); exact hw|apply (F.empty_mem_tg C M H w)].
Qed.
Lemma small_piSet : forall w a b f,
  w <> 0 -> f ∈ P.piSet C M a b -> f ∈ P.tg C M w ->
  a ∈ P.tg C M w /\ forall x, x ∈ a -> P.app C M f x ∈ P.tg C M w.
Proof.
  intros w a b f hw hf hsmall.
  pose proof (@P.tg_positive V C M H w hw) as hU.
  assert (hp : forall x, x ∈ a -> P.kpair C x (P.app C M f x) ∈ f).
  { intros x hx; rewrite <- (P.graph_app_eq M H a b f hf) at 2; apply (P.mem_graph H); exists x; auto. }
  assert (huu : P.union C (P.union C f) ∈ P.tg C M w) by (apply (P.tg_union_mem M H); [exact hU|apply (P.tg_union_mem M H); assumption]).
  split.
  - eapply (@P.tg_subset_mem V C); [exact hU|exact huu|].
    intros x hx; apply (P.union_spec H); exists (P.sing C x); split.
    + apply (P.union_spec H); exists (P.kpair C x (P.app C M f x)); split; [apply hp; exact hx|].
      apply (P.pair_spec H); left; reflexivity.
    + apply (P.mem_sing H); reflexivity.
  - intros x hx; eapply (@P.tg_trans V C); [exact hU|exact huu|].
    eapply (@P.pair_right_double_union V C H); apply hp; exact hx.
Qed.
Lemma mem_piV_of_app : forall a b d f,
  f ∈ piV a b -> (forall x, x ∈ a -> IsTy (b x)) -> (forall x, x ∈ a -> IsTy (d x)) ->
  (forall x, x ∈ a -> app f x ∈ d x) -> f ∈ piV a d.
Proof. intros a b d f hf hb hd happ; rewrite <- (@lamV_eta V ST a f b hf hb); exact (@lamV_mem V ST a (fun x => app f x) d happ hd). Qed.
Lemma pt_mem_piV_iff : forall a b, (forall x, x ∈ a -> IsTy (b x)) ->
  (Pt ∈ piV a b <-> forall x, x ∈ a -> Pt ∈ b x).
Proof.
  intros a b hb; split.
  - intros hp x hx; pose proof (@app_mem_piV V ST a Pt x b hp hx) as hm.
    change (P.app C M Pt x ∈ b x) in hm; rewrite (P.app_pt C M x) in hm; exact hm.
  - intro hp; pose proof (@lamV_mem V ST a (fun _ => Pt) b hp hb) as hm.
    rewrite (@lamV_eq_pt V ST a (fun _ => Pt) (fun _ _ => eq_refl)) in hm; exact hm.
Qed.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Definition underBoth (r : HM.FrameRel) a : HM.FrameRel := fun s s' =>
  exists x rho rho', s = push x rho /\ s' = push x rho' /\ r rho rho' /\
    x ∈ interp cval env phi rho a /\ x ∈ interp cval env phi rho' a.
Definition AccOn w q (r : HM.FrameRel) bound e := forall rho rho0, r rho rho0 -> forall x,
  SmallAt w x -> x ∈ interp cval env phi rho e ->
  exists b (g : V -> Occ), F.Subset C b (bound rho) /\
    (forall j, j ∈ b -> Adm q (g j) /\ Holds rho (g j)) /\
    forall rho', r rho rho' -> (forall j, j ∈ b -> Holds rho' (g j)) -> x ∈ interp cval env phi rho' e.
Definition SizeOn w (r : @HM.FrameRel V) (bound : (nat -> V) -> V) := forall rho rho0, r rho rho0 -> SmallAt w (bound rho).
Definition PtOn (r : HM.FrameRel) e := forall rho rho', r rho rho' ->
  Pt ∈ interp cval env phi rho e -> Pt ∈ interp cval env phi rho' e.
Definition PtFreeOn (q : nat -> nat -> Prop) (r : HM.FrameRel) := forall rho rho0, r rho rho0 -> forall i vs,
  q i (length vs) -> ~ Pt ∈ SpineModel.apps (rho i) vs.
Lemma ptFree_underBoth : forall q r a, PtFreeOn q r -> PtFreeOn (shiftQ q) (underBoth r a).
Proof.
  intros q r a h s s0 [x [rho [rho0 [-> [-> [hr _]]]]]] [|i] vs hq; [contradiction|].
  apply (h rho rho0 hr i vs hq).
Qed.
Lemma constOn_acc : forall w q r e, HM.ConstOn cval env phi r e -> AccOn w q r (fun _ => E) e.
Proof.
  intros w q r e he rho rho0 hr x hxw hx; exists E,(fun _ => (0,([],E))); split.
  - apply F.subset_refl.
  - split; [intros j hj; exfalso; exact (P.not_mem_empty M H j hj)|].
    intros rho' hr' hs; rewrite <- (he rho rho' hr'); exact hx.
Qed.
Lemma accOn_eqOn : forall w q r (p : (nat -> V) -> Prop) bound e f,
  (forall rho rho', r rho rho' -> p rho /\ p rho') ->
  (forall rho, p rho -> interp cval env phi rho e = interp cval env phi rho f) ->
  AccOn w q r bound f -> AccOn w q r bound e.
Proof.
  intros w q r p bound e f hdom he hf rho rho0 hr x hxw hx.
  rewrite (he rho (proj1 (hdom rho rho0 hr))) in hx.
  destruct (hf rho rho0 hr x hxw hx) as [b [g [hb [hg hs]]]]; exists b,g; split; [exact hb|split; [exact hg|]].
  intros rho' hr' ht; rewrite (he rho' (proj2 (hdom rho rho' hr'))); exact (hs rho' hr' ht).
Qed.
Lemma accOn_holeApp : forall w q r h es, q h (length es) -> Forall (HM.ConstOn cval env phi r) es ->
  AccOn w q r (fun _ => P.unit C M) (mkAppN (EBVar h) es).
Proof.
  intros w q r h es hq he rho rho0 hr x hxw hx; rewrite SpineModel.interp_apps in hx; simpl in hx.
  exists (P.unit C M),(fun _ => (h,(map (interp cval env phi rho) es,x))); split; [apply F.subset_refl|split].
  - intros j hj; split; [unfold Adm; simpl; rewrite length_map; exact hq|exact hx].
  - intros rho' hr' hs; rewrite SpineModel.interp_apps; simpl.
    assert (hm : map (interp cval env phi rho) es = map (interp cval env phi rho') es).
    { apply map_ext_in; intros e hin; rewrite Forall_forall in he; exact (he e hin rho rho' hr'). }
    rewrite <- hm; exact (hs Pt (proj2 (P.mem_sing H Pt Pt) eq_refl)).
Qed.
Lemma constOn_ptOn : forall r e, HM.ConstOn cval env phi r e -> PtOn r e.
Proof. intros r e h rho rho' hr hp; rewrite <- (h rho rho' hr); exact hp. Qed.
Lemma ptOn_holeApp : forall q r h es, PtFreeOn q r -> q h (length es) -> PtOn r (mkAppN (EBVar h) es).
Proof.
  intros q r h es hf hq rho rho' hr hp; exfalso; rewrite SpineModel.interp_apps in hp; simpl in hp.
  apply (hf rho rho' hr h (map (interp cval env phi rho) es)); [rewrite length_map; exact hq|exact hp].
Qed.
Theorem ptOn_pi : forall r a b, HM.ConstOn cval env phi r a -> HM.FibTyOn cval env phi r a b ->
  PtOn (underBoth r a) b -> PtOn r (EForall a b).
Proof.
  intros r a b ha ht hb rho rho' hr hp; simpl in hp |- *.
  rewrite <- (ha rho rho' hr); apply pt_mem_piV_iff.
  - intros x hx; apply (proj2 (ht rho rho' hr)); rewrite <- (ha rho rho' hr); exact hx.
  - intros x hx; apply hb with (rho:=push x rho).
    + exists x,rho,rho'; repeat split; auto; rewrite <- (ha rho rho' hr); exact hx.
    + apply (proj1 (pt_mem_piV_iff _ _ (proj1 (ht rho rho' hr))) hp x hx).
Qed.
Definition piBound w a bound rho :=
  if P.decide M (SmallAt w (interp cval env phi rho a)) then
    P.sigmaPairs C (interp cval env phi rho a) (fun x => bound (push x rho)) else E.
Context (OccChoice : P.Meta (V -> Occ)).
Lemma skolem_occ : forall s (q : V -> V -> (V -> Occ) -> Prop),
  (forall x, x ∈ s -> exists b g, q x b g) ->
  exists (bf : V -> V) (gf : V -> V -> Occ), forall x, x ∈ s -> q x (bf x) (gf x).
Proof.
  intros s q hq; set (bf := fun x => if P.decide M (x ∈ s) then P.select M (fun b => exists g, q x b g) else E).
  set (gf := fun x => if P.decide M (x ∈ s) then P.select OccChoice (q x (bf x)) else fun _ => (0,([],E))).
  exists bf,gf; intros x hx; unfold gf; destruct (P.decide M (x ∈ s)); [|contradiction].
  apply (P.select_spec OccChoice); unfold bf; destruct (P.decide M (x ∈ s)); [|contradiction].
  apply (P.select_spec M); exact (hq x hx).
Qed.
Theorem accOn_pi : forall w q r a b bound,
  HM.ConstOn cval env phi r a -> AccOn w (shiftQ q) (underBoth r a) bound b ->
  HM.FibTyOn cval env phi r a b -> (w <> 0 -> PtOn (underBoth r a) b) ->
  AccOn w q r (piBound w a bound) (EForall a b).
Proof.
  intros w q r a b bound ha hb ht hp rho rho0 hr f hfw hf; simpl in hf.
  assert (ht0 : forall x, x ∈ interp cval env phi rho a -> IsTy (interp cval env phi (push x rho) b)) by exact (proj1 (ht rho rho0 hr)).
  assert (ht' : forall rho', r rho rho' -> forall x, x ∈ interp cval env phi rho a -> IsTy (interp cval env phi (push x rho') b)).
  { intros rho' hr' x hx; apply (proj2 (ht rho rho' hr')); rewrite <- (ha rho rho' hr'); exact hx. }
  destruct (P.decide M (SmallAt w (interp cval env phi rho a))) as [hsmall|hlarge].
  - assert (happw : forall x, x ∈ interp cval env phi rho a -> SmallAt w (app f x)).
    { intros x hx hw; destruct (P.decide M (f = Pt)) as [->|hn].
      - change (P.app C M Pt x ∈ P.tg C M w); rewrite (P.app_pt C M x); apply small_pt; exact hw.
      - exact (proj2 (small_piSet w _ _ f hw (@mem_piSet_of_mem_piV V ST _ f _ hf hn) (hfw hw)) x hx). }
    destruct (skolem_occ (interp cval env phi rho a)
      (fun x bs g => F.Subset C bs (bound (push x rho)) /\
        (forall j, j ∈ bs -> Adm (shiftQ q) (g j) /\ Holds (push x rho) (g j)) /\
        forall s', underBoth r a (push x rho) s' -> (forall j, j ∈ bs -> Holds s' (g j)) -> app f x ∈ interp cval env phi s' b))
      as [bf [gf hsk]].
    { intros x hx; apply (hb (push x rho) (push x rho0)).
      - exists x,rho,rho0; repeat split; auto; rewrite <- (ha rho rho0 hr); exact hx.
      - apply happw; exact hx.
      - exact (@app_mem_piV V ST _ f x _ hf hx). }
    assert (hne : forall x j, x ∈ interp cval env phi rho a -> j ∈ bf x -> fst (gf x j) <> 0).
    { intros x j hx hj; exact (proj1 (adm_shift_down q (gf x j) (proj1 (proj1 (proj2 (hsk x hx)) j hj)))). }
    exists (P.sigmaPairs C (interp cval env phi rho a) bf),
      (fun p => down (gf (P.sfst C M p) (P.ssnd C M p))); split.
    + intros p hmem; apply (P.mem_sigmaPairs H) in hmem as [x [j [hx [hj ->]]]].
      unfold piBound; destruct (P.decide M (SmallAt w (interp cval env phi rho a))); [|contradiction].
      apply (P.mem_sigmaPairs H); exists x,j; split; [exact hx|split; [exact (proj1 (hsk x hx) j hj)|reflexivity]].
    + split.
      * intros p hmem; apply (P.mem_sigmaPairs H) in hmem as [x [j [hx [hj ->]]]].
        rewrite (P.sfst_kpair M H),(P.ssnd_kpair M H).
        destruct (proj1 (proj2 (hsk x hx)) j hj) as [had hhold]; split.
        -- exact (proj2 (adm_shift_down q (gf x j) had)).
        -- apply (proj1 (holds_push_down rho x (gf x j) (hne x j hx hj))); exact hhold.
      * intros rho' hr' hs; simpl; rewrite <- (ha rho rho' hr').
        apply (mem_piV_of_app _ _ _ f hf ht0 (ht' rho' hr')); intros x hx.
        apply (proj2 (proj2 (hsk x hx)) (push x rho')).
        -- exists x,rho,rho'; repeat split; auto; rewrite <- (ha rho rho' hr'); exact hx.
        -- intros j hj; apply (proj2 (holds_push_down rho' x (gf x j) (hne x j hx hj))).
           assert (hmem : P.kpair C x j ∈ P.sigmaPairs C (interp cval env phi rho a) bf) by (apply (P.mem_sigmaPairs H); exists x,j; auto).
           pose proof (hs _ hmem) as hh; rewrite (P.sfst_kpair M H),(P.ssnd_kpair M H) in hh; exact hh.
  - assert (hw : w <> 0) by (intro he; subst w; apply hlarge; intros h0; contradiction).
    assert (he : f = Pt).
    { destruct (P.decide M (f = Pt)) as [he|hn]; [exact he|exfalso; apply hlarge; intros hw'].
      exact (proj1 (small_piSet w _ _ f hw' (@mem_piSet_of_mem_piV V ST _ f _ hf hn) (hfw hw'))). }
    subst f; exists E,(fun _ => (0,([],E))); split; [apply (F.empty_subset C M H)|split].
    + intros j hj; exfalso; exact (P.not_mem_empty M H j hj).
    + intros rho' hr' hs; simpl; rewrite <- (ha rho rho' hr'); apply pt_mem_piV_iff; [exact (ht' rho' hr')|].
      intros x hx; apply (hp hw (push x rho) (push x rho')).
      * exists x,rho,rho'; repeat split; auto; rewrite <- (ha rho rho' hr'); exact hx.
      * exact (proj1 (pt_mem_piV_iff _ _ ht0) hf x hx).
Qed.
Theorem sizeOn_pi : forall w r a bound, HM.ConstOn cval env phi r a ->
  SizeOn w (underBoth r a) bound -> SizeOn w r (piBound w a bound).
Proof.
  intros w r a bound ha hb rho rho0 hr hw; unfold piBound.
  destruct (P.decide M (SmallAt w (interp cval env phi rho a))) as [hs|hn]; [|apply (F.empty_mem_tg C M H)].
  apply (P.tg_sigmaPairs_mem M H); [apply (P.tg_positive M H); exact hw|apply hs; exact hw|].
  intros x hx; apply (hb (push x rho) (push x rho0)); [|exact hw].
  exists x,rho,rho0; repeat split; auto; rewrite <- (ha rho rho0 hr); exact hx.
Qed.
End Derived.
End HoleAccessibility.
Print Assumptions HoleAccessibility.accOn_pi.
Print Assumptions HoleAccessibility.sizeOn_pi.
