(** Primitive upstream foundation and derived operations.
    Source: ConLeche/SetTheory/Core.lean and Derive/*.lean at UPSTREAM.lock.json.
    Classical decision and selection are explicit META-LOGIC parameters,
    corresponding to Lean's Classical.choice / HOL's SELECT_AX. They are
    not hidden global assumptions or additional derived set-theory laws. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.

Set Implicit Arguments.

Module Primitive.

Record Ops (V : Type) := {
  mem : V -> V -> Prop;
  pair : V -> V -> V;
  union : V -> V;
  power : V -> V;
  image : (V -> V) -> V -> V;
  chain : nat -> V
}.
Arguments mem {V} _ _ _.
Arguments pair {V} _ _ _.
Arguments union {V} _ _.
Arguments power {V} _ _.
Arguments image {V} _ _ _.
Arguments chain {V} _ _.

Definition Equinumerous {V} (C : Ops V) (a u : V) :=
  exists f : V -> V,
    (forall x, mem C x a -> mem C (f x) u) /\
    (forall x y, mem C x a -> mem C y a -> f x = f y -> x = y) /\
    (forall z, mem C z u -> exists x, mem C x a /\ f x = z).

Definition TG {V} (C : Ops V) (u : V) :=
  (forall y z, mem C y u -> mem C z y -> mem C z u) /\
  (forall y z, mem C y u -> (forall w, mem C w z -> mem C w y) -> mem C z u) /\
  (forall y, mem C y u -> exists p, mem C p u /\
    forall z, (forall w, mem C w z -> mem C w y) -> mem C z p) /\
  (forall y, (forall w, mem C w y -> mem C w u) -> Equinumerous C y u \/ mem C y u).

Record Laws {V} (C : Ops V) : Prop := {
  ext : forall x y, (forall z, mem C z x <-> mem C z y) -> x = y;
  pair_spec : forall z a b, mem C z (pair C a b) <-> z = a \/ z = b;
  union_spec : forall z a, mem C z (union C a) <-> exists y, mem C y a /\ mem C z y;
  power_spec : forall z a, mem C z (power C a) <-> forall w, mem C w z -> mem C w a;
  regularity : forall a, (exists x, mem C x a) ->
    exists x, mem C x a /\ ~ exists z, mem C z x /\ mem C z a;
  image_spec : forall f a z, mem C z (image C f a) <-> exists x, mem C x a /\ z = f x;
  chain_mem : forall n, mem C (chain C n) (chain C (S n));
  chain_tg : forall n, TG C (chain C n)
}.

Record Meta (V : Type) := {
  decide : forall P : Prop, {P} + {~ P};
  select : (V -> Prop) -> V;
  select_spec : forall P, (exists x, P x) -> P (select P)
}.
Arguments decide {V} _ _.
Arguments select {V} _ _.

Section Derived.
Context {V : Type} (C : Ops V) (M : Meta V) (H : Laws C).
Local Notation "x ∈ y" := (mem C x y) (at level 50).

Lemma classic : forall P : Prop, P \/ ~ P.
Proof. intro P; destruct (decide M P); tauto. Qed.

Lemma tg_trans : forall u y z, TG C u -> y ∈ u -> z ∈ y -> z ∈ u.
Proof. intros u y z [h _]; eauto. Qed.

Lemma empty_exists : exists e : V, forall z, ~ z ∈ e.
Proof.
  destruct (regularity H (chain C 1)) as [e [he hmin]].
  - exists (chain C 0). apply chain_mem; exact H.
  - exists e. intros z hz. apply hmin. exists z. split; [exact hz|].
    eapply tg_trans; [apply chain_tg; exact H|exact he|exact hz].
Qed.

Definition empty : V := select M (fun e => forall z, ~ z ∈ e).
Lemma not_mem_empty : forall z, ~ z ∈ empty.
Proof. unfold empty. apply (select_spec M). exact empty_exists. Qed.

Definition sing a := pair C a a.
Lemma mem_sing : forall z a, z ∈ sing a <-> z = a.
Proof. intros; unfold sing; rewrite (pair_spec H); tauto. Qed.

Lemma not_mem_self : forall x, ~ x ∈ x.
Proof.
  intros x hx. destruct (regularity H (sing x)) as [y [hy hymin]].
  - exists x. apply mem_sing; reflexivity.
  - apply mem_sing in hy. subst y. apply hymin.
    exists x. split; [exact hx|apply mem_sing; reflexivity].
Qed.
Lemma no_two_cycle : forall a b, a ∈ b -> ~ b ∈ a.
Proof.
  intros a b hab hba. destruct (regularity H (pair C a b)) as [x [hx hmin]].
  - exists a. apply (pair_spec H); left; reflexivity.
  - apply (pair_spec H) in hx. destruct hx as [-> | ->]; apply hmin.
    + exists b. split; [exact hba|apply (pair_spec H); right; reflexivity].
    + exists a. split; [exact hab|apply (pair_spec H); left; reflexivity].
Qed.

Definition sep (a : V) (P : V -> Prop) : V :=
  if decide M (exists x, x ∈ a /\ P x) then
    image C (fun x => if decide M (P x) then x else select M (fun w => w ∈ a /\ P w)) a
  else empty.

Lemma mem_sep : forall a P z, z ∈ sep a P <-> z ∈ a /\ P z.
Proof.
  intros a P z. unfold sep. destruct (decide M (exists x, x ∈ a /\ P x)) as [hex|hn].
  - pose proof (select_spec M (fun w => w ∈ a /\ P w) hex) as hs.
    rewrite (image_spec H). split.
    + intros [w [hw ->]]. destruct (decide M (P w)); auto.
    + intros [hz hp]. exists z. split; [exact hz|].
      destruct (decide M (P z)); congruence.
  - split; [intro hz; exfalso; eapply not_mem_empty; eauto|].
    intros hz. exfalso. apply hn. exists z; exact hz.
Qed.

Lemma image_congr : forall a f g,
  (forall x, x ∈ a -> f x = g x) -> image C f a = image C g a.
Proof.
  intros a f g heq. apply (ext H). intro z. rewrite !(image_spec H).
  split; intros [x [hx ->]]; exists x; split; [exact hx| |exact hx|].
  - apply heq; exact hx.
  - symmetry; apply heq; exact hx.
Qed.

Lemma sing_inj : forall a b, sing a = sing b -> a = b.
Proof.
  intros a b heq. assert (a ∈ sing b) by (rewrite <- heq; apply mem_sing; reflexivity).
  now apply mem_sing in H0.
Qed.
Lemma union_sing : forall a, union C (sing a) = a.
Proof.
  intro a. apply (ext H). intro z. rewrite (union_spec H).
  split.
  - intros [y [hy hz]]. apply mem_sing in hy; now subst y.
  - intro hz; exists a; split; [apply mem_sing; reflexivity|exact hz].
Qed.
Lemma pair_eq_sing : forall a b d, pair C a b = sing d -> a = d /\ b = d.
Proof.
  intros a b d heq. split; apply mem_sing; rewrite <- heq; apply (pair_spec H); auto.
Qed.

Definition kpair a b := pair C (sing a) (pair C a b).

Lemma kpair_inj_left : forall a b d e, kpair a b = kpair d e -> a = d.
Proof.
  intros a b d e heq.
  assert (hm : sing a ∈ kpair d e) by
    (rewrite <- heq; unfold kpair; apply (pair_spec H); auto).
  unfold kpair in hm. apply (pair_spec H) in hm. destruct hm as [hs|hs].
  - now apply sing_inj in hs.
  - symmetry in hs. apply pair_eq_sing in hs. intuition congruence.
Qed.
Lemma pair_inj_fixed : forall a b e, pair C a b = pair C a e -> b = e.
Proof.
  intros a b e heq.
  assert (hb : b = a \/ b = e).
  { apply (pair_spec H). rewrite <- heq; apply (pair_spec H); auto. }
  assert (he : e = a \/ e = b).
  { apply (pair_spec H). rewrite heq; apply (pair_spec H); auto. }
  destruct hb, he; congruence.
Qed.
Lemma kpair_inj : forall a b d e, kpair a b = kpair d e <-> a = d /\ b = e.
Proof.
  intros a b d e. split; [intro heq|intros [-> ->]; reflexivity].
  pose proof (kpair_inj_left a b d e heq) as had. subst d. split; [reflexivity|].
  unfold kpair in heq. apply pair_inj_fixed in heq. now apply pair_inj_fixed in heq.
Qed.

Definition ptTag := pair C empty (sing (sing empty)).
Definition pt := sing ptTag.
Definition unit := sing pt.
Definition prop := power C unit.

Lemma empty_mem_tag : empty ∈ ptTag.
Proof. unfold ptTag; apply (pair_spec H); auto. Qed.
Lemma tag_ne_sing : forall a, ptTag <> sing a.
Proof.
  intros a heq. unfold ptTag in heq. apply pair_eq_sing in heq as [he hs].
  assert (heq : empty = sing (sing empty)) by congruence.
  assert (hm : sing empty ∈ sing (sing empty)) by (apply mem_sing; reflexivity).
  rewrite <- heq in hm. exact (not_mem_empty _ hm).
Qed.
Lemma tag_ne_kpair : forall a b, ptTag <> kpair a b.
Proof.
  intros a b heq. pose proof empty_mem_tag as hm. rewrite heq in hm.
  unfold kpair in hm. apply (pair_spec H) in hm. destruct hm as [hs|hp].
  - assert (a ∈ empty) by (rewrite hs; apply mem_sing; reflexivity).
    exact (not_mem_empty _ H0).
  - assert (a ∈ empty) by (rewrite hp; apply (pair_spec H); auto).
    exact (not_mem_empty _ H0).
Qed.
Lemma mem_pt : forall x, x ∈ pt <-> x = ptTag.
Proof. intro x; apply mem_sing. Qed.
Lemma pt_inhabited : ptTag ∈ pt.
Proof. apply mem_pt; reflexivity. Qed.
Lemma pt_ne_empty : pt <> empty.
Proof. intro heq; pose proof pt_inhabited as hm; rewrite heq in hm; exact (not_mem_empty _ hm). Qed.
Lemma pt_ne_kpair : forall a b, pt <> kpair a b.
Proof.
  intros a b heq.
  assert (sing a ∈ pt) by (rewrite heq; unfold kpair; apply (pair_spec H); auto).
  apply mem_pt in H0. apply (tag_ne_sing a). symmetry; exact H0.
Qed.
Lemma pt_subsingleton : forall x y, x ∈ pt -> y ∈ pt -> x = y.
Proof. intros x y hx hy; apply mem_pt in hx,hy; congruence. Qed.
Lemma mem_prop : forall a, a ∈ prop <-> forall z, z ∈ a -> z = pt.
Proof. intro a; unfold prop; rewrite (power_spec H). unfold unit; setoid_rewrite mem_sing; reflexivity. Qed.
Lemma pt_not_mem_prop : ~ pt ∈ prop.
Proof.
  intro hp. pose proof (proj1 (mem_prop pt) hp _ pt_inhabited) as heq.
  pose proof empty_mem_tag as hm. rewrite heq in hm. apply mem_pt in hm.
  pose proof empty_mem_tag as htag. rewrite <- hm in htag. exact (not_mem_empty _ htag).
Qed.

Definition graph (f : V -> V) (a : V) := image C (fun x => kpair x (f x)) a.
Lemma mem_graph : forall f a p, p ∈ graph f a <-> exists x, x ∈ a /\ p = kpair x (f x).
Proof. intros; apply (image_spec H). Qed.
Lemma graph_congr : forall a f g, (forall x, x ∈ a -> f x = g x) -> graph f a = graph g a.
Proof. intros a f g heq; apply image_congr; intros x hx; now rewrite (heq x hx). Qed.
Lemma graph_ne_pt : forall f a, graph f a <> pt.
Proof.
  intros f a heq. pose proof pt_inhabited as hm. rewrite <- heq in hm.
  apply mem_graph in hm as [x [_ hx]]. exact (tag_ne_kpair _ _ hx).
Qed.
Lemma kpair_ne_empty : forall a b, kpair a b <> empty.
Proof.
  intros a b heq. assert (hm : sing a ∈ kpair a b) by (unfold kpair; apply (pair_spec H); auto).
  rewrite heq in hm. exact (not_mem_empty _ hm).
Qed.
Lemma graph_not_mem_pt : forall f a, ~ graph f a ∈ pt.
Proof.
  intros f a hm. apply mem_pt in hm. pose proof empty_mem_tag as he.
  rewrite <- hm in he. apply mem_graph in he as [x [_ hx]].
  apply (kpair_ne_empty x (f x)); symmetry; exact hx.
Qed.

Definition app (f x : V) :=
  if decide M (f = pt) then pt
  else union C (sep (union C (union C f)) (fun y => kpair x y ∈ f)).

Lemma app_pt : forall x, app pt x = pt.
Proof. intro x; unfold app; destruct (decide M (pt = pt)); congruence. Qed.
Lemma pair_right_double_union : forall f x y, kpair x y ∈ f -> y ∈ union C (union C f).
Proof.
  intros f x y hp. apply (union_spec H). exists (pair C x y). split.
  - apply (union_spec H). exists (kpair x y). split; [exact hp|].
    unfold kpair; apply (pair_spec H); auto.
  - apply (pair_spec H); auto.
Qed.
Lemma app_unique : forall f x y, f <> pt -> kpair x y ∈ f ->
  (forall z, kpair x z ∈ f -> z = y) -> app f x = y.
Proof.
  intros f x y hne hp hu. unfold app. destruct (decide M (f = pt)); [contradiction|].
  assert (heq : sep (union C (union C f)) (fun z => kpair x z ∈ f) = sing y).
  { apply (ext H). intro z. rewrite mem_sep, mem_sing. split.
    - intros [_ hz]; apply hu; exact hz.
    - intro hz; subst z; split; [eapply pair_right_double_union; eauto|exact hp]. }
  rewrite heq; apply union_sing.
Qed.
Lemma app_graph : forall f a x, x ∈ a -> app (graph f a) x = f x.
Proof.
  intros f a x hx. apply app_unique.
  - apply graph_ne_pt.
  - apply mem_graph; exists x; auto.
  - intros y hy. apply mem_graph in hy as [z [hz heq]].
    apply kpair_inj in heq as [-> heq]. exact heq.
Qed.

Definition sigmaPairs (a : V) (b : V -> V) :=
  union C (image C (fun x => image C (fun y => kpair x y) (b x)) a).
Lemma mem_sigmaPairs : forall a b p, p ∈ sigmaPairs a b <->
  exists x y, x ∈ a /\ y ∈ b x /\ p = kpair x y.
Proof.
  intros a b p; unfold sigmaPairs; rewrite (union_spec H). split.
  - intros [w [hw hp]]. apply (image_spec H) in hw as [x [hx ->]].
    apply (image_spec H) in hp as [y [hy ->]]. exists x,y; auto.
  - intros [x [y [hx [hy ->]]]]. exists (image C (fun z => kpair x z) (b x)). split.
    + apply (image_spec H). exists x; auto.
    + apply (image_spec H). exists y; auto.
Qed.
Lemma sigmaPairs_congr : forall a b d,
  (forall x, x ∈ a -> b x = d x) -> sigmaPairs a b = sigmaPairs a d.
Proof.
  intros a b d heq; unfold sigmaPairs. f_equal. apply image_congr.
  intros x hx; now rewrite (heq x hx).
Qed.

Definition piSet (a : V) (b : V -> V) :=
  sep (power C (sigmaPairs a b))
    (fun f => forall x, x ∈ a -> exists y, kpair x y ∈ f /\ forall z, kpair x z ∈ f -> z = y).
Lemma mem_piSet : forall a b f, f ∈ piSet a b <->
  (forall p, p ∈ f -> p ∈ sigmaPairs a b) /\
  (forall x, x ∈ a -> exists y, kpair x y ∈ f /\ forall z, kpair x z ∈ f -> z = y).
Proof. intros; unfold piSet; rewrite mem_sep, (power_spec H); reflexivity. Qed.
Lemma piSet_congr : forall a b d,
  (forall x, x ∈ a -> b x = d x) -> piSet a b = piSet a d.
Proof. intros; unfold piSet; now rewrite (sigmaPairs_congr a b d H0). Qed.

Lemma graph_mem_piSet : forall a b f,
  (forall x, x ∈ a -> f x ∈ b x) -> graph f a ∈ piSet a b.
Proof.
  intros a b f hf; apply mem_piSet; split.
  - intros p hp; apply mem_graph in hp as [x [hx ->]].
    apply mem_sigmaPairs; exists x,(f x); auto.
  - intros x hx; exists (f x); split; [apply mem_graph; exists x; auto|].
    intros y hy; apply mem_graph in hy as [z [hz heq]].
    apply kpair_inj in heq as [-> heq]; exact heq.
Qed.
Lemma ne_pt_of_mem_piSet : forall a b f, f ∈ piSet a b -> f <> pt.
Proof.
  intros a b f hf heq; subst f.
  destruct (proj1 (mem_piSet a b pt) hf) as [hsub _].
  pose proof (hsub _ pt_inhabited) as htag.
  apply mem_sigmaPairs in htag as [x [y [_ [_ heq]]]].
  exact (tag_ne_kpair _ _ heq).
Qed.
Lemma pair_mem_pi_value : forall a b f x y,
  f ∈ piSet a b -> kpair x y ∈ f -> x ∈ a /\ app f x = y.
Proof.
  intros a b f x y hf hp.
  destruct (proj1 (mem_piSet a b f) hf) as [hsub htotal].
  pose proof (hsub _ hp) as hs. apply mem_sigmaPairs in hs as [u [v [hu [hv heq]]]].
  apply kpair_inj in heq as [heq1 heq2]; subst u; subst v. split; [exact hu|].
  destruct (htotal _ hu) as [z [hz huniq]].
  apply app_unique; [eapply ne_pt_of_mem_piSet; eauto|exact hp|].
  intros w hw. rewrite (huniq _ hw), (huniq _ hp); reflexivity.
Qed.
Lemma app_mem_piSet : forall a b f x,
  f ∈ piSet a b -> x ∈ a -> app f x ∈ b x.
Proof.
  intros a b f x hf hx. destruct (proj1 (mem_piSet a b f) hf) as [hsub htotal].
  destruct (htotal x hx) as [y [hy huniq]].
  destruct (pair_mem_pi_value a b f x y hf hy) as [_ happ]. rewrite happ.
  pose proof (hsub _ hy) as hs; apply mem_sigmaPairs in hs as [u [v [hu [hv heq]]]].
  apply kpair_inj in heq as [heq1 heq2]; now subst u; subst v.
Qed.
Lemma app_pair : forall a b f x,
  f ∈ piSet a b -> x ∈ a -> kpair x (app f x) ∈ f.
Proof.
  intros a b f x hf hx. destruct (proj1 (mem_piSet a b f) hf) as [_ htotal].
  destruct (htotal x hx) as [y [hy _]].
  destruct (pair_mem_pi_value a b f x y hf hy) as [_ happ]. now rewrite happ.
Qed.
Lemma graph_app_eq : forall a b f, f ∈ piSet a b -> graph (fun x => app f x) a = f.
Proof.
  intros a b f hf. apply (ext H). intro p. rewrite mem_graph; split.
  - intros [x [hx ->]]. eapply app_pair; eauto.
  - intro hp. destruct (proj1 (mem_piSet a b f) hf) as [hsub _].
    pose proof (hsub _ hp) as hs. apply mem_sigmaPairs in hs as [x [y [hx [hy heq]]]].
    exists x; split; [exact hx|]. subst p.
    destruct (pair_mem_pi_value a b f x y hf hp) as [_ happ]. now rewrite happ.
Qed.
Lemma piSet_dom_unique : forall a b d e f, f ∈ piSet a b -> f ∈ piSet d e -> a = d.
Proof.
  intros a b d e f hf hg. apply (ext H); intro x; split; intro hx.
  - pose proof (app_pair a b f x hf hx) as hp.
    exact (proj1 (pair_mem_pi_value d e f x (app f x) hg hp)).
  - pose proof (app_pair d e f x hg hx) as hp.
    exact (proj1 (pair_mem_pi_value a b f x (app f x) hf hp)).
Qed.

Definition sfst (p : V) :=
  if decide M (exists a b, p = kpair a b) then select M (fun a => exists b, p = kpair a b) else pt.
Definition ssnd (p : V) :=
  if decide M (exists a b, p = kpair a b) then select M (fun b => p = kpair (sfst p) b) else pt.
Lemma sfst_kpair : forall a b, sfst (kpair a b) = a.
Proof.
  intros a b; unfold sfst. destruct (decide M (exists x y, kpair a b = kpair x y)) as [hex|hn].
  - destruct (select_spec M _ hex) as [y hy]. apply kpair_inj in hy; symmetry; tauto.
  - exfalso; apply hn; exists a,b; reflexivity.
Qed.
Lemma ssnd_kpair : forall a b, ssnd (kpair a b) = b.
Proof.
  intros a b; unfold ssnd; rewrite sfst_kpair.
  destruct (decide M (exists x y, kpair a b = kpair x y)) as [hex|hn].
  - assert (hw : exists y, kpair a b = kpair a y) by (exists b; reflexivity).
    pose proof (select_spec M _ hw) as hy. apply kpair_inj in hy; symmetry; tauto.
  - exfalso; apply hn; exists a,b; reflexivity.
Qed.

Lemma tg_subset_mem : forall u a b, TG C u -> a ∈ u ->
  (forall z, z ∈ b -> z ∈ a) -> b ∈ u.
Proof. intros u a b [_ [h _]]; eauto. Qed.
Lemma tg_power_mem : forall u a, TG C u -> a ∈ u -> power C a ∈ u.
Proof.
  intros u a ht ha. pose proof ht as hparts. destruct hparts as [_ [_ [hp _]]].
  destruct (hp a ha) as [p [hpU hsub]].
  eapply tg_subset_mem; [exact ht|exact hpU|].
  intros z hz; apply hsub; exact (proj1 (power_spec H z a) hz).
Qed.
Lemma tg_sep_mem : forall u a P, TG C u -> a ∈ u -> sep a P ∈ u.
Proof.
  intros u a P ht ha; eapply tg_subset_mem; [exact ht|exact ha|].
  intros z hz; apply mem_sep in hz; tauto.
Qed.

Lemma tg_covered_mem : forall u i s g, TG C u -> i ∈ u ->
  (forall x, x ∈ s -> x ∈ u) ->
  (forall b, b ∈ s -> exists x, x ∈ i /\ g x = b) -> s ∈ u.
Proof.
  intros u i s g ht hi hsub hcov.
  pose proof ht as hparts. destruct hparts as [htrans [hsubset [hpowers hsmall]]].
  destruct (hsmall s hsub) as [[f [hinto [hinj hsurj]]]|hs]; [|exact hs].
  set (d := sep i (fun x => ~ x ∈ f (g x))).
  assert (hd : d ∈ u).
  { apply (hsubset i d hi). intros z hz; unfold d in hz; apply mem_sep in hz; tauto. }
  destruct (hsurj d hd) as [b [hb hfb]].
  destruct (hcov b hb) as [j [hj hgj]].
  assert (hm : j ∈ d <-> j ∈ i /\ ~ j ∈ f (g j)) by (unfold d; apply mem_sep).
  rewrite hgj, hfb in hm. tauto.
Qed.
Lemma tg_image_mem : forall u a f, TG C u -> a ∈ u ->
  (forall x, x ∈ a -> f x ∈ u) -> image C f a ∈ u.
Proof.
  intros u a f ht ha hf. eapply tg_covered_mem with (i:=a) (g:=f); eauto.
  - intros z hz; apply (image_spec H) in hz as [x [hx ->]]; auto.
  - intros z hz; apply (image_spec H) in hz as [x [hx ->]]; exists x; auto.
Qed.
Lemma tg_empty_mem : forall u a, TG C u -> a ∈ u -> empty ∈ u.
Proof.
  intros u a ht ha; eapply tg_subset_mem; [exact ht|exact ha|].
  intros z hz; exfalso; exact (not_mem_empty _ hz).
Qed.
Lemma tg_pair_mem : forall u a b, TG C u -> a ∈ u -> b ∈ u -> pair C a b ∈ u.
Proof.
  intros u a b ht ha hb.
  assert (he : empty ∈ u) by (eapply tg_empty_mem; eauto).
  assert (hi : power C (power C empty) ∈ u) by (apply tg_power_mem; auto; apply tg_power_mem; auto).
  eapply tg_covered_mem with (i:=power C (power C empty))
    (g:=fun x => if decide M (x = empty) then a else b); [exact ht|exact hi| |].
  - intros z hz; apply (pair_spec H) in hz; destruct hz as [-> | ->]; assumption.
  - intros z hz; apply (pair_spec H) in hz; destruct hz as [-> | ->].
    + exists empty; split.
      * apply (power_spec H); intros w hw; exfalso; exact (not_mem_empty _ hw).
      * destruct (decide M (empty = empty)); congruence.
    + exists (power C empty); split; [apply (power_spec H); auto|].
      destruct (decide M (power C empty = empty)) as [heq|hne]; [exfalso|reflexivity].
      assert (hm : empty ∈ power C empty) by (apply (power_spec H); auto).
      rewrite heq in hm; exact (not_mem_empty _ hm).
Qed.
Lemma tg_sing_mem : forall u a, TG C u -> a ∈ u -> sing a ∈ u.
Proof. intros; apply tg_pair_mem; auto. Qed.
Lemma tg_kpair_mem : forall u a b, TG C u -> a ∈ u -> b ∈ u -> kpair a b ∈ u.
Proof. intros; unfold kpair; apply tg_pair_mem; auto; [apply tg_sing_mem|apply tg_pair_mem]; auto. Qed.

Lemma tg_union_mem : forall u s, TG C u -> s ∈ u -> union C s ∈ u.
Proof.
  intros u s ht hs.
  assert (hsub : forall z, z ∈ union C s -> z ∈ u).
  { intros z hz; apply (union_spec H) in hz as [w [hw hz]].
    eapply tg_trans; [exact ht| |exact hz]; eapply tg_trans; eauto. }
  pose proof ht as hparts. destruct hparts as [htrans [hsubset [hpowers hsmall]]].
  destruct (hsmall (union C s) hsub) as [[f [hinto [hinj hsurj]]]|hm]; [|exact hm].
  assert (himg : forall w, w ∈ s -> image C f w ∈ u).
  { intros w hw; apply tg_image_mem; auto.
    - exact (htrans s w hs hw).
    - intros x hx; apply hinto; apply (union_spec H); exists w; auto. }
  set (big := image C (fun w => image C f w) s).
  assert (hbig : big ∈ u) by (unfold big; apply tg_image_mem; auto).
  destruct (hsurj big hbig) as [x [hx hfx]].
  apply (union_spec H) in hx as [w [hw hx]].
  assert (h1 : big ∈ image C f w).
  { apply (image_spec H); exists x; split; [exact hx|symmetry; exact hfx]. }
  assert (h2 : image C f w ∈ big).
  { unfold big; apply (image_spec H); exists w; auto. }
  exfalso; exact (no_two_cycle _ _ h1 h2).
Qed.
Lemma tg_sigmaPairs_mem : forall u a b, TG C u -> a ∈ u ->
  (forall x, x ∈ a -> b x ∈ u) -> sigmaPairs a b ∈ u.
Proof.
  intros u a b ht ha hb; unfold sigmaPairs; apply tg_union_mem; [exact ht|].
  apply tg_image_mem; auto. intros x hx.
  apply tg_image_mem; auto. intros y hy. apply tg_kpair_mem; auto.
  - eapply tg_trans; eauto.
  - eapply tg_trans; [exact ht|apply hb; exact hx|exact hy].
Qed.
Lemma tg_piSet_mem : forall u a b, TG C u -> a ∈ u ->
  (forall x, x ∈ a -> b x ∈ u) -> piSet a b ∈ u.
Proof.
  intros; unfold piSet; apply tg_sep_mem; auto; apply tg_power_mem; auto.
  apply tg_sigmaPairs_mem; auto.
Qed.

Lemma chain_mem_lt : forall n m, m < n -> chain C m ∈ chain C n.
Proof.
  induction n as [|n ih]; intros m hlt; [lia|].
  destruct (Nat.eq_dec m n) as [->|hne]; [apply (chain_mem H)|].
  eapply tg_trans; [apply (chain_tg H)|apply (chain_mem H)|apply ih; lia].
Qed.
Lemma tg_pt_mem : forall u a, TG C u -> a ∈ u -> pt ∈ u.
Proof.
  intros u a ht ha.
  assert (he : empty ∈ u) by (eapply tg_empty_mem; eauto).
  unfold pt, ptTag; apply tg_sing_mem; auto; apply tg_pair_mem; auto.
  apply tg_sing_mem; auto; apply tg_sing_mem; auto.
Qed.
Lemma tg_prop_mem : forall u a, TG C u -> a ∈ u -> prop ∈ u.
Proof.
  intros; unfold prop, unit; apply tg_power_mem; auto; apply tg_sing_mem; auto.
  eapply tg_pt_mem; eauto.
Qed.

Definition tg (n : nat) := match n with 0 => prop | S k => chain C (S (S k)) end.
Lemma tg_positive : forall n, n <> 0 -> TG C (tg n).
Proof. intros [|n] hn; [contradiction|apply (chain_tg H)]. Qed.
Lemma tg_mem_succ : forall n, tg n ∈ tg (S n).
Proof.
  intros [|n]; simpl; [|apply (chain_mem H)].
  eapply tg_trans with (y:=chain C 1); [apply (chain_tg H)|apply (chain_mem H)|].
  eapply tg_prop_mem; [apply (chain_tg H)|apply (chain_mem H)].
Qed.
Lemma tg_subset_succ : forall n x, x ∈ tg n -> x ∈ tg (S n).
Proof.
  intros n x hx; eapply tg_trans; [apply tg_positive; discriminate|apply tg_mem_succ|exact hx].
Qed.
Lemma tg_mono : forall n m x, m <= n -> x ∈ tg m -> x ∈ tg n.
Proof.
  induction n as [|n ih]; intros m x hle hx.
  - assert (m=0) by lia; now subst m.
  - destruct (Nat.eq_dec m (S n)) as [->|hne]; [exact hx|].
    apply tg_subset_succ; apply (ih m x); [lia|exact hx].
Qed.
Lemma sep_mem_tg : forall n a P, a ∈ tg n -> sep a P ∈ tg n.
Proof.
  intros [|n] a P ha.
  - apply mem_prop. intros z hz; apply mem_sep in hz as [hz _].
    exact (proj1 (mem_prop a) ha z hz).
  - apply tg_sep_mem; [apply tg_positive; discriminate|exact ha].
Qed.
Lemma piSet_mem_tg : forall n a b, n <> 0 -> a ∈ tg n ->
  (forall x, x ∈ a -> b x ∈ tg n) -> piSet a b ∈ tg n.
Proof. intros; apply tg_piSet_mem; auto; apply tg_positive; auto. Qed.

End Derived.
End Primitive.
