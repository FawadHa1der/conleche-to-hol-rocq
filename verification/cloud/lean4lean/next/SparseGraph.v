(** A finitary model of dependent graph spaces. The order on inputs
    is reversed because a graph observed on a larger approximation
    must include the output observations already available on smaller
    inputs. Closure of a value is relative to its type. *)
From Stdlib Require Export List.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

#[local] Set Warnings "-register-all".
Inductive token : Type :=
| atom
| ty (t : token)
| arr (F : list token) (t : token).
Inductive below : token -> token -> Prop :=
| below_refl s : below s s
| below_arr F G s t :
    (forall f, In f F -> exists g, In g G /\ below g f) ->
    below s t -> below (arr F s) (arr G t).


Definition Val := token -> Prop.
Definition sub (X Y : Val) := forall t, X t -> Y t.
Definition eqv (X Y : Val) := forall t, X t <-> Y t.
Definition D (A : Val) : Val := fun t => A (ty t).
Definition El (A X : Val) :=
  sub X (D A) /\ (forall s t, X s -> D A t -> below s t -> X t).
Definition C (A : Val) (F : list token) : Val :=
  fun s => D A s /\ exists f, In f F /\ below f s.
Definition finite_in (F : list token) (X : Val) := forall t, In t F -> X t.

Definition app (f X : Val) : Val :=
  fun t => exists F, finite_in F X /\ f (arr F t).
Definition lam (A : Val) (b : Val -> Val) : Val :=
  fun w => match w with
  | arr F t => finite_in F (D A) /\ b (C A F) t
  | _ => False
  end.
Definition pi (A : Val) (B : Val -> Val) : Val :=
  fun w => match w with
  | ty (arr F t) => finite_in F (D A) /\ D (B (C A F)) t
  | _ => False
  end.

Record system := {
  active : list token -> Prop;
  step : list token -> list token -> Prop;
  start : exists i, active i;
  join : forall i j, active i -> active j -> exists k, active k /\ step i k /\ step j k
}.
Definition chain J (p : list token -> Val) :=
  forall i j, active J i -> active J j -> step J i j -> sub (p i) (p j).
Definition sup J (p : list token -> Val) : Val :=
  fun t => exists i, active J i /\ p i t.
Definition monotone (b : Val -> Val) :=
  forall X Y, sub X Y -> sub (b X) (b Y).
Definition continuous (b : Val -> Val) :=
  monotone b /\ forall J p, chain J p ->
  eqv (b (sup J p)) (sup J (fun i => b (p i))).

Lemma sub_refl X : sub X X.
Proof.
  intros t h. exact h.
Qed.

Arguments sub_refl X t _ : clear implicits.

Lemma sub_trans X Y Z : sub X Y -> sub Y Z -> sub X Z.
Proof.
  intros a b t h. exact (b t (a t h)).
Qed.

Lemma eqv_refl X : eqv X X.
Proof.
  intros t. reflexivity.
Qed.

Lemma eqv_trans X Y Z : eqv X Y -> eqv Y Z -> eqv X Z.
Proof.
  intros e f t. transitivity (Y t); auto.
Qed.

Lemma eqv_sym X Y : eqv X Y -> eqv Y X.
Proof.
  intros e t. symmetry. apply e.
Qed.

Lemma El_congr A A' X X' : eqv A A' -> eqv X X' -> El A X -> El A' X'.
Proof.
  intros e f [dx h]. split.
  - intros s z. apply e, dx, f. exact z.
  - intros s t hs ht st. apply f. apply (h s t); [apply f|apply e|]; assumption.
Qed.

(** Transitivity in both directions supports recursion on either
    position of the contravariant input comparison. *)
Lemma below_trans x y z : below x y -> below y z -> below x z.
Proof.
  assert (both : forall a b, below a b ->
      (forall c, below b c -> below a c) /\
      (forall c, below c a -> below c b)).
  { fix ih 3. intros a b h. destruct h as [s|F G s t le st].
    - split; auto.
    - split; intros c r; inversion r as [|U V u v d uv]; subst.
      + exact (below_arr le st).
      + apply below_arr.
        * intros f hf. destruct (le f hf) as [g [hg gf]].
          destruct (d g hg) as [h [hh hle]].
          exact (ex_intro _ h (conj hh (proj2 (ih _ _ gf) _ hle))).
        * exact (proj1 (ih _ _ st) _ uv).
      + exact (below_arr le st).
      + apply below_arr.
        * intros e he. destruct (d e he) as [f [hf fe]].
          destruct (le f hf) as [g [hg gf]].
          exact (ex_intro _ g (conj hg (proj1 (ih _ _ gf) _ fe))).
        * exact (proj2 (ih _ _ st) _ uv). }
  intros a b. exact (proj1 (both _ _ a) _ b).
Qed.

Lemma C_el A F : El A (C A F).
Proof.
  split.
  - intros s h. exact (proj1 h).
  - intros s t [_ [f [hf fs]]] dt st.
    exact (conj dt (ex_intro _ f (conj hf (below_trans fs st)))).
Qed.

Lemma sub_C A A' F : sub A A' -> sub (C A F) (C A' F).
Proof. intros a s [d p]. exact (conj (a _ d) p). Qed.

Lemma finite_mono F X Y : finite_in F X -> sub X Y -> finite_in F Y.
Proof. intros h e s k. exact (e _ (h s k)). Qed.

Lemma sub_D A A' : sub A A' -> sub (D A) (D A').
Proof. intros a t. exact (a (ty t)). Qed.

Lemma mono_eq b X Y : monotone b -> eqv X Y -> eqv (b X) (b Y).
Proof.
  intros mono e t. split.
  - apply (mono X Y (fun s => proj1 (e s))).
  - apply (mono Y X (fun s => proj2 (e s))).
Qed.

Lemma app_mono f f' x x' : sub f f' -> sub x x' -> sub (app f x) (app f' x').
Proof.
  intros e d t [F [h a]]. exact (ex_intro _ F (conj (finite_mono h d) (e _ a))).
Qed.

Lemma lam_mono A A' b b' : sub A A' ->
  (forall X Y, sub X Y -> sub (b X) (b' Y)) -> sub (lam A b) (lam A' b').
Proof.
  intros a h [|t|F t]; [auto|auto|].
  intros [ok w]. exact (conj (finite_mono ok (sub_D a)) (h _ _ (@sub_C A A' F a) _ w)).
Qed.

Lemma pi_mono A A' B B' : sub A A' ->
  (forall X Y, sub X Y -> sub (B X) (B' Y)) -> sub (pi A B) (pi A' B').
Proof.
  intros a h [|[|t|F t]|]; try exact (fun k => k).
  intros [ok w]. exact (conj (finite_mono ok (sub_D a)) (h _ _ (@sub_C A A' F a) _ w)).
Qed.

Lemma app_congr f f' x x' :
  eqv f f' -> eqv x x' -> eqv (app f x) (app f' x').
Proof.
  intros e d t. split.
  - apply app_mono; intros s; [apply e|apply d].
  - apply app_mono; intros s; [apply e|apply d].
Qed.

(** A finite collection of observations comes from a common stage. *)
Lemma finite_sup J p F :
  chain J p -> finite_in F (sup J p) ->
  exists i, active J i /\ finite_in F (p i).
Proof.
  intro ch. induction F as [|t F ih]; intros h.
  - destruct (start J) as [i ok]. exists i. split; [exact ok|].
    intros s hs. contradiction.
  - destruct (h t (or_introl eq_refl)) as [i [ai pi]].
    destruct (ih (fun s hs => h s (or_intror hs))) as [j [aj pj]].
    destruct (@join J i j ai aj) as [k [ak [ik jk]]].
    exists k. split; [exact ak|].
    intros s [<-|hs]; [exact (ch i k ai ak ik t pi)|exact (ch j k aj ak jk s (pj s hs))].
Qed.

Lemma sup_upper J p i : active J i -> sub (p i) (sup J p).
Proof. intros ai s h. exists i. now split. Qed.

Lemma app_sup J f x : chain J f -> chain J x ->
  eqv (app (sup J f) (sup J x)) (sup J (fun i => app (f i) (x i))).
Proof.
  intros cf cx t. split.
  - intros [F [fx [i [ai fi]]]].
    destruct (finite_sup cx fx) as [j [aj fj]].
    destruct (@join J i j ai aj) as [k [ak [ik jk]]].
    exists k. split; [exact ak|]. exists F. split.
    + exact (finite_mono fj (cx j k aj ak jk)).
    + exact (cf i k ai ak ik _ fi).
  - intros [i [ai w]]. exact (app_mono (@sup_upper J f i ai) (@sup_upper J x i ai) w).
Qed.

(** Relative closure commutes with directed unions for fixed F. *)
Lemma C_sup J A F :
  eqv (C (sup J A) F) (sup J (fun i => C (A i) F)).
Proof.
  intros s. split.
  - intros [[i [ai d]] h]. exact (ex_intro _ i (conj ai (conj d h))).
  - intros [i [ai [d h]]]. split; [exists i|]; auto.
Qed.

Lemma binder_sup J A b bs F s : chain J A -> monotone b ->
  (forall i j, active J i -> active J j -> step J i j ->
     forall X Y, sub X Y -> sub (bs i X) (bs j Y)) ->
  (forall p, chain J p -> eqv (b (sup J p)) (sup J (fun i => bs i (p i)))) ->
  (finite_in F (D (sup J A)) /\ b (C (sup J A) F) s <->
   exists i, active J i /\ finite_in F (D (A i)) /\ bs i (C (A i) F) s).
Proof.
  intros ch mono bc sb.
  assert (cc : chain J (fun i => C (A i) F)).
  { intros i j ai aj ij. apply sub_C, ch; assumption. }
  assert (dc : chain J (fun i => D (A i))).
  { intros i j ai aj ij. apply sub_D, ch; assumption. }
  rewrite (mono_eq mono (C_sup J A F) s), (sb _ cc s).
  split.
  - intros [ok [i [ai y]]].
    destruct (finite_sup dc ok) as [j [aj d]].
    destruct (@join J i j ai aj) as [k [ak [ik jk]]].
    exists k. split; [exact ak|]. split.
    + exact (finite_mono d (dc j k aj ak jk)).
    + exact (bc i k ai ak ik _ _ (cc i k ai ak ik) _ y).
  - intros [i [ai [ok y]]]. split.
    + exact (finite_mono ok (sub_D (@sup_upper J A i ai))).
    + now exists i.
Qed.

Lemma lam_sup J A b bs : chain J A -> monotone b ->
  (forall i j, active J i -> active J j -> step J i j ->
     forall X Y, sub X Y -> sub (bs i X) (bs j Y)) ->
  (forall p, chain J p -> eqv (b (sup J p)) (sup J (fun i => bs i (p i)))) ->
  eqv (lam (sup J A) b) (sup J (fun i => lam (A i) (bs i))).
Proof.
  intros ch mono bc sb [|v|F t]; try (split; [contradiction|intros [i [_ h]]; contradiction]).
  exact (@binder_sup J A b bs F t ch mono bc sb).
Qed.

Lemma pi_sup J A B Bs : chain J A -> monotone B ->
  (forall i j, active J i -> active J j -> step J i j ->
     forall X Y, sub X Y -> sub (Bs i X) (Bs j Y)) ->
  (forall p, chain J p -> eqv (B (sup J p)) (sup J (fun i => Bs i (p i)))) ->
  eqv (pi (sup J A) B) (sup J (fun i => pi (A i) (Bs i))).
Proof.
  intros ch mono bc sb [|[|v|F t]|]; try (split; [contradiction|intros [i [_ h]]; contradiction]).
  exact (@binder_sup J A B Bs F (ty t) ch mono bc sb).
Qed.

Lemma binder_congr A A' b b' F t : eqv A A' ->
  (forall X, El A X -> eqv (b X) (b' X)) -> continuous b' ->
  (finite_in F (D A) /\ b (C A F) t <-> finite_in F (D A') /\ b' (C A' F) t).
Proof.
  intros e hb [mono _].
  assert (c : eqv (C A F) (C A' F)).
  { intros s. split; apply sub_C; intro x; apply e. }
  rewrite (hb _ (C_el A F) t), (mono_eq mono c t).
  split; intros [ok h]; split; [|assumption| |assumption];
    intros x inx; apply e; exact (ok x inx).
Qed.

Lemma lam_congr A A' b b' : eqv A A' ->
  (forall X, El A X -> eqv (b X) (b' X)) -> continuous b' ->
  eqv (lam A b) (lam A' b').
Proof.
  intros e hb cont [|v|F t]; try reflexivity.
  exact (@binder_congr A A' b b' F t e hb cont).
Qed.

Lemma pi_congr A A' B B' : eqv A A' ->
  (forall X, El A X -> eqv (B X) (B' X)) -> continuous B' ->
  eqv (pi A B) (pi A' B').
Proof.
  intros e hb cont [|[|v|F t]|]; try reflexivity.
  exact (@binder_congr A A' B B' F (ty t) e hb cont).
Qed.

(** For a valid X the closures of finite sublists form a directed
    family with union X. Only this restricted approximation lemma is
    needed for typed beta and application. *)
Lemma C_contains A F : finite_in F (D A) -> finite_in F (C A F).
Proof.
  intros ok t h. exact (conj (ok _ h) (ex_intro _ t (conj h (below_refl t)))).
Qed.

Lemma C_sub A X F : El A X -> finite_in F X -> sub (C A F) X.
Proof.
  intros [_ h] ok t [d [f [hf r]]]. exact (h _ _ (ok _ hf) d r).
Qed.

Lemma C_grow A F G :
  (forall f, In f F -> exists g, In g G /\ below g f) ->
  sub (C A F) (C A G).
Proof.
  intros h t [d [f [hf r]]]. destruct (h f hf) as [g [hg gf]].
  exact (conj d (ex_intro _ g (conj hg (below_trans gf r)))).
Qed.

Lemma included_below F G : incl F G ->
  forall f, In f F -> exists g, In g G /\ below g f.
Proof.
  intros e f hf. exact (ex_intro _ f (conj (e f hf) (below_refl f))).
Qed.

Definition approximations (X : Val) : system.
Proof.
  refine {| active := fun F => finite_in F X; step := @incl token |}.
  - exists []. intros t h. contradiction.
  - intros F G f g. exists (F ++ G). split.
    + intros t h. apply in_app_iff in h. destruct h; auto.
    + split; [apply incl_appl|apply incl_appr]; apply incl_refl.
Defined.

Lemma approximate A X b t : El A X -> continuous b ->
  b X t -> exists F, finite_in F X /\ b (C A F) t.
Proof.
  intros x [mono cont] h.
  assert (ch : chain (approximations X) (C A)).
  { intros F G _ _ le. apply C_grow, included_below. exact le. }
  assert (e : eqv X (sup (approximations X) (C A))).
  { intros s. split.
    - intro hs. assert (single : finite_in [s] X).
      { intros y [<-|[]]. exact hs. }
      exists [s]. split; [exact single|].
      exact (@C_contains A [s] (finite_mono single (proj1 x)) s (or_introl eq_refl)).
    - intros [F [ok p]]. exact (@C_sub A X F x ok s p). }
  exact (proj1 (cont _ _ ch t) (proj1 (mono_eq mono e t) h)).
Qed.

Lemma beta A b X : continuous b -> El A X -> eqv (app (lam A b) X) (b X).
Proof.
  intros c x t. split.
  - intros [F [ok [_ h]]]. exact (proj1 c _ _ (C_sub x ok) _ h).
  - intro h. destruct (approximate x c h) as [F [ok w]].
    exists F. exact (conj ok (conj (finite_mono ok (proj1 x)) w)).
Qed.

Lemma lam_el A B b : continuous b ->
  (forall X, El A X -> El (B X) (b X)) -> El (pi A B) (lam A b).
Proof.
  intros [mono _] h. split.
  - intros [|u|F t] w; try contradiction. destruct w as [ok out].
    exact (conj ok (proj1 (h _ (C_el A F)) t out)).
  - intros s t inlam d st. destruct st as [|F G s t r le]; [exact inlam|].
    destruct inlam as [ok out]. destruct d as [ok' dt].
    split; [exact ok'|].
    exact (proj2 (h _ (C_el A G)) _ _ (mono _ _ (@C_grow A F G r) s out) dt le).
Qed.

Lemma app_el A B f X : continuous B -> El (pi A B) f -> El A X ->
  El (B X) (app f X).
Proof.
  intros c [g up] x. split.
  - intros s [F [ok fs]].
    exact (proj1 c _ _ (C_sub x ok) (ty s) (proj2 (g _ fs))).
  - intros s t [F [ok fs]] dt st.
    destruct (@approximate A X B (ty t) x c dt) as [H [oh ht]].
    set (G := F ++ H).
    assert (og : finite_in G X).
    { intros u p. apply in_app_iff in p. destruct p; auto. }
    exists G. split; [exact og|].
    apply (up (arr F s) _ fs).
    + split; [exact (finite_mono og (proj1 x))|].
      apply (proj1 c (C A H) (C A G)); [|exact ht].
      apply C_grow, included_below, incl_appr, incl_refl.
    + apply below_arr; [apply included_below, incl_appl, incl_refl|exact st].
Qed.

Lemma eta A B f : continuous B -> El (pi A B) f ->
  eqv (lam A (fun x => app f x)) f.

Proof.
  intros c hf [|t|F t].
  - split; [contradiction|intro h; exact (proj1 hf _ h)].
  - split; [contradiction|intro h; exact (proj1 hf _ h)].
  - split.
    + intros [ok z]. pose proof (proj1 (app_el c hf (C_el A F)) _ z) as dt.
      destruct z as [G [og fgt]]. apply (proj2 hf _ (arr F t) fgt (conj ok dt)).
      apply below_arr; [intros g hg; exact (proj2 (og _ hg))|apply below_refl].
    + intro ft. pose proof (proj1 (proj1 hf _ ft)) as ok.
      exact (conj ok (ex_intro _ F (conj (C_contains ok) ft))).
Qed.

Print Assumptions below_trans.
Print Assumptions El_congr.
Print Assumptions C_el.
Print Assumptions app_sup.
Print Assumptions lam_sup.
Print Assumptions pi_sup.
Print Assumptions lam_congr.
Print Assumptions pi_congr.
Print Assumptions approximate.
Print Assumptions beta.
Print Assumptions lam_el.
Print Assumptions app_el.
Print Assumptions eta.
