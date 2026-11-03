(** Typed application spines and telescope fitting for actual iota rules.
    These lemmas recover typed arguments from graded spines, rather than
    adding runtime type tests to an upstream unconditional reduction. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
Import ListNotations.
Set Implicit Arguments.
Module SpineModel.
Section Spines.
Context {V : Type} `{ST : SetTheory V}.
Fixpoint apps (f : V) (xs : list V) : V := match xs with
  | [] => f | x::xs => apps (app f x) xs end.
Lemma apps_pt : forall xs, apps pt xs = pt.
Proof. induction xs; simpl; [reflexivity|rewrite app_pt; exact IHxs]. Qed.
Lemma apps_ne_pt : forall f xs, apps f xs <> pt -> f <> pt.
Proof. intros f xs hn ->; apply hn; apply apps_pt. Qed.
Lemma apps_append : forall xs ys f, apps f (xs++ys) = apps (apps f xs) ys.
Proof. induction xs; intros ys f; simpl; auto. Qed.
Inductive Slots : V -> list V -> Prop :=
  | slots_nil : forall f, Slots f []
  | slots_cons : forall f a xs p A B,
      f ∈ˢ piR p A B -> a ∈ˢ A ->
      (p = true -> isPropFibres A B) -> (p = false -> IsTy A) ->
      Slots (app f a) xs -> Slots f (a::xs).
Lemma slot_domain : forall f a A B,
  f ∈ˢ piV A B -> f <> pt ->
  (exists p A' B', f ∈ˢ piR p A' B' /\ a ∈ˢ A') -> a ∈ˢ A.
Proof.
  intros f a A B hf hn [p [A' [B' [hf' ha]]]].
  destruct p.
  - exfalso; apply hn; exact (eq_pt_of_mem_piR_true hf').
  - pose proof (piSet_dom_unique (mem_piSet_of_mem_piV hf hn) hf') as he.
    rewrite he; exact ha.
Qed.
Lemma slots_typed_cons : forall f a xs A B,
  Slots f (a::xs) -> apps f (a::xs) <> pt -> f ∈ˢ piV A B ->
  a ∈ˢ A /\ Slots (app f a) xs /\ app f a ∈ˢ B a /\ apps (app f a) xs <> pt.
Proof.
  intros f a xs A B hs hn hf; inversion hs; subst.
  assert (ha : a ∈ˢ A).
  { eapply slot_domain; [exact hf|exact (@apps_ne_pt f (a::xs) hn)|]; eauto. }
  split; [exact ha|split; [assumption|split; [exact (app_mem_piV hf ha)|exact hn]]].
Qed.
Lemma slots_cons_piV : forall f a xs A B,
  f ∈ˢ piV A B -> a ∈ˢ A -> IsTy A ->
  Slots (app f a) xs -> Slots f (a::xs).
Proof.
  intros f a xs A B hf ha hA hs.
  destruct (classic_em (isPropFibres A B)) as [hp|hp].
  - rewrite (piV_true hp) in hf.
    eapply slots_cons with (p:=true); eauto; discriminate.
  - rewrite (piV_false hp) in hf.
    eapply slots_cons with (p:=false); eauto; discriminate.
Qed.
Variable (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Lemma interp_apps : forall xs f rho,
  interp cval env phi rho (mkAppN f xs) = apps (interp cval env phi rho f) (map (interp cval env phi rho) xs).
Proof. induction xs; intros f rho; simpl; auto. Qed.
Lemma wellDenoted_spine_inv : forall xs f rho,
  WellDenoted cval env phi rho (mkAppN f xs) ->
  WellDenoted cval env phi rho f /\ Forall (WellDenoted cval env phi rho) xs /\
  Slots (interp cval env phi rho f) (map (interp cval env phi rho) xs).
Proof.
  induction xs as [|a xs ih]; intros f rho hw; simpl in *.
  - split; [exact hw|split; constructor].
  - destruct (ih (EApp f a) rho hw) as [hwa [hws hs]].
    destruct hwa as [hwf [hwa [p [A [B [hf [ha [hp ht]]]]]]]].
    split; [exact hwf|split; [constructor; assumption|]].
    eapply slots_cons; eauto.
Qed.
Lemma wellDenoted_spine_of_slots : forall xs f rho,
  WellDenoted cval env phi rho f -> Forall (WellDenoted cval env phi rho) xs ->
  Slots (interp cval env phi rho f) (map (interp cval env phi rho) xs) ->
  WellDenoted cval env phi rho (mkAppN f xs).
Proof.
  induction xs as [|a xs ih]; intros f rho hwf hwa hs; [exact hwf|].
  inversion hwa; subst. inversion hs; subst.
  apply ih; [|assumption|assumption].
  split; [exact hwf|split; [assumption|]].
  do 3 eexists; repeat split; eauto.
Qed.
Fixpoint teleArity (n : nat) (T : Expr) : bool := match n,T with
  | 0,_ => true | S n,EForall _ B => teleArity n B | _,_ => false end.
Inductive TeleFit : (nat -> V) -> Expr -> list V -> V -> Prop :=
  | fit_nil : forall rho T, TeleFit rho T [] (interp cval env phi rho T)
  | fit_cons : forall rho A B a xs rest,
      a ∈ˢ interp cval env phi rho A ->
      TeleFit (push a rho) B xs rest -> TeleFit rho (EForall A B) (a::xs) rest.
Lemma fit_nil_inv : forall rho T rest, TeleFit rho T [] rest -> rest = interp cval env phi rho T.
Proof. intros; inversion H; reflexivity. Qed.
Lemma slots_of_fit : forall xs rho T rest f,
  TeleFit rho T xs rest -> WellDenoted cval env phi rho T ->
  f ∈ˢ interp cval env phi rho T -> Slots f xs /\ apps f xs ∈ˢ rest.
Proof.
  induction xs as [|a xs ih]; intros rho T rest f hfit hw hf.
  - apply fit_nil_inv in hfit; subst rest; split; [constructor|exact hf].
  - inversion hfit; subst; clear hfit.
    cbn [WellDenoted] in hw; destruct hw as [hwA [hA [hwB hB]]].
    assert (ha : a ∈ˢ interp cval env phi rho A) by assumption.
    destruct (ih (push a rho) B rest (app f a)) as [hs hm].
    + assumption.
    + exact (hwB a ha).
    + exact (@app_mem_piV V ST _ f a _ hf ha).
    + split; [eapply slots_cons_piV; eauto|exact hm].
Qed.
Lemma typed_spine_fits : forall xs f rho T,
  Slots f xs -> apps f xs <> pt ->
  teleArity (length xs) T = true ->
  WellDenoted cval env phi rho T -> f ∈ˢ interp cval env phi rho T ->
  exists rest, TeleFit rho T xs rest /\ apps f xs ∈ˢ rest.
Proof.
  induction xs as [|a xs ih]; intros f rho T hs hn har hw hf.
  - exists (interp cval env phi rho T); split; [constructor|exact hf].
  - destruct T; try discriminate.
    inversion hs; subst. cbn [WellDenoted] in hw; destruct hw as [hwA [hA [hwB hB]]].
    assert (ha : a ∈ˢ interp cval env phi rho T1).
    { eapply slot_domain; [exact hf|exact (@apps_ne_pt f (a::xs) hn)|]. eauto. }
    destruct (ih (app f a) (push a rho) T2) as [rest [hfit hmem]].
    + assumption.
    + exact hn.
    + exact har.
    + exact (hwB a ha).
    + exact (@app_mem_piV V ST _ f a _ hf ha).
    + exists rest; split; [constructor; assumption|exact hmem].
Qed.
Lemma wellDenoted_app_typed : forall rho f a A B,
  WellDenoted cval env phi rho f -> WellDenoted cval env phi rho a ->
  interp cval env phi rho f ∈ˢ piV A B -> interp cval env phi rho a ∈ˢ A -> IsTy A ->
  WellDenoted cval env phi rho (EApp f a).
Proof.
  intros rho f a A B hwf hwa hf ha hA; split; [exact hwf|split; [exact hwa|]].
  destruct (classic_em (isPropFibres A B)) as [hp|hp].
  - exists true,A,B; rewrite (piV_true hp) in hf; repeat split; auto; discriminate.
  - exists false,A,B; rewrite (piV_false hp) in hf; repeat split; auto; discriminate.
Qed.
Lemma wellDenoted_of_fit : forall xs f rho rhoT T rest,
  TeleFit rhoT T (map (interp cval env phi rho) xs) rest ->
  WellDenoted cval env phi rhoT T -> WellDenoted cval env phi rho f ->
  interp cval env phi rho f ∈ˢ interp cval env phi rhoT T ->
  Forall (WellDenoted cval env phi rho) xs ->
  WellDenoted cval env phi rho (mkAppN f xs) /\ interp cval env phi rho (mkAppN f xs) ∈ˢ rest.
Proof.
  induction xs as [|a xs ih]; intros f rho rhoT T rest hfit hwT hwf hf hws; simpl in *.
  - apply fit_nil_inv in hfit; subst rest; auto.
  - inversion hfit; subst; clear hfit. inversion hws; subst; clear hws.
    cbn [WellDenoted] in hwT; destruct hwT as [hwA [hA [hwB hB]]].
    eapply ih.
    + eassumption.
    + apply hwB; assumption.
    + eapply wellDenoted_app_typed; eauto.
    + exact (@app_mem_piV V ST (interp cval env phi rhoT A)
        (interp cval env phi rho f) (interp cval env phi rho a)
        (fun x => interp cval env phi (push x rhoT) B) hf H3).
    + assumption.
Qed.
End Spines.
End SpineModel.
Print Assumptions SpineModel.typed_spine_fits.
Print Assumptions SpineModel.wellDenoted_of_fit.
