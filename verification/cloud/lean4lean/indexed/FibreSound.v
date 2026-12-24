(** Interpret both genuine dependent iota equations. At each instance
    either a token distinguishes the two indices, or all elements of
    every target fibre agree. No decidability of graph membership. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import LimitDecl LimitTelescope ConstantGraph FibreRec.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition tracks (sorts:VLevel -> Val) v :=
  forall u, D (sorts u) (ty atom) \/ Graph.thin sorts (vlevel_inst [u] v).

Lemma fibre_el S H M i : El (mot S H) M -> El (T S) i -> El H (fib M i emp).
Proof.
  intros m hi.
  pose proof (regular_bind (@pi_mono) (@pi_sup)
    (app_regular (regular_fixed (family S)) (regular_index 0))
    (regular_fixed H)) as reg.
  exact (app_el (@regular_cont _ (fun _ => emp) (regular_fixed H))
    (app_el (@regular_cont _ (fun _ => emp) reg) m hi)
    (SparseSound.empty_el _)).
Qed.

Section Model.
Context (sorts:VLevel -> Val) (v:VLevel).
Definition read c us :=
  let u := hd VLZero us in
  if name_eqb c nameF then rec (sorts u) (sorts (vlevel_inst [u] v))
  else if name_eqb c nameB then family (sorts u) else emp.

Lemma read_congr : (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  forall c u t, vlevel_equiv u t -> read c [u] = read c [t].
Proof.
  intros h c u t e. unfold read. cbn [hd].
  rewrite (h u t e), (h _ _ (vlevel_inst_congr
    (Forall2_cons u t e (Forall2_nil _)) (vlevel_equiv_refl v))). reflexivity.
Qed.

Theorem signature : (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  ConstantGraph.signature sorts read (env v).
Proof.
  intros h W c ci us vs lookup _ _ len eq s.
  change ((if name_eqb c nameF then Some (vcv_const (recVal v))
    else if name_eqb c nameR then Some (vcv_const rVal)
    else if name_eqb c nameL then Some (vcv_const lVal)
    else if name_eqb c nameB then Some (vcv_const bVal) else None) = Some ci) in lookup.
  assert (one : vc_uvars ci = 1).
  { repeat destruct (name_eqb _ _) in lookup; inversion lookup; reflexivity. }
  rewrite one in len. destruct us as [|u [|t us]]; try discriminate.
  inversion eq as [|x y l k e tail]; subst. split.
  - rewrite (read_congr h c e). apply eqv_refl.
  - destruct (name_eqb c nameF) eqn:f.
    + injection lookup as <-. apply name_eqb_eq in f. subst c.
      exact (rec_el (sorts u) (sorts (vlevel_inst [u] v))).
    + destruct (name_eqb c nameR) eqn:r.
      * injection lookup as <-. apply name_eqb_eq in r. subst c. apply SparseSound.empty_el.
      * destruct (name_eqb c nameL) eqn:l.
        -- injection lookup as <-. apply name_eqb_eq in l. subst c. apply SparseSound.empty_el.
        -- destruct (name_eqb c nameB) eqn:b; [|discriminate].
           injection lookup as <-. apply name_eqb_eq in b. subst c.
           change (El (pi (T (sorts u)) (fun _ => sorts VLZero)) (family (sorts u))).
           apply lam_el; [exact (@regular_cont _ (fun _ => emp) (regular_fixed emp))|].
           intros. apply SparseSound.empty_el.
Qed.

Lemma bind_valid G A x y b :
  ConstantGraph.Valid sorts read (A::G) x y b ->
  ConstantGraph.Valid sorts read G (VLam A x) (VLam A y) (VForallE A b).
Proof.
  intros a s g. cbn [ConstantGraph.denote]. split.
  - eapply lam_congr; [apply eqv_refl| |apply ConstantGraph.denote_cont].
    intros z t. exact (proj1 (a _ (ConstantGraph.extend g t))).
  - apply lam_el; [apply ConstantGraph.denote_cont|].
    intros z t. exact (proj2 (a _ (ConstantGraph.extend g t))).
Qed.

Theorem rules : tracks sorts v -> ConstantGraph.rules sorts read (env v).
Proof.
  intros ok W G df ks h _ len.
  change (df = rule v (LimitDecl.Q a) (R a) 0 \/ df = rule v (LimitDecl.P a) (L a) 1 \/ False) in h.
  destruct h as [->|[->|[]]]; destruct ks as [|u [|t ks]]; try discriminate;
    apply bind_valid; apply bind_valid; apply bind_valid;
    intros s [[[g m] x] y];
    set (S := sorts u); set (H := sorts (vlevel_inst [u] v));
    change (El (mot S H) (s 2)) in m;
    change (El (fib (s 2) (P S) emp) (s 1)) in x;
    change (El (fib (s 2) (Q S) emp) (s 0)) in y.
  - pose proof (eqv_trans (rec_beta m x y (Q_el S) (SparseSound.empty_el _))
      (@pick_right S H _ (s 1) (s 0) (ok u) (fibre_el m (Q_el S)) y)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) y)).
  - pose proof (eqv_trans (rec_beta m x y (P_el S) (SparseSound.empty_el _))
      (@pick_left S H _ (s 1) (s 0) (ok u) (fibre_el m (P_el S)) x)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) x)).
Qed.

Theorem separate : Graph.Hierarchy sorts ->
  (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  tracks sorts v -> forall W u, D (sorts u) (ty atom) ->
  ~ VIsDefEqU (env v) W [] (LimitDecl.P u) (LimitDecl.Q u).
Proof.
  intros sem ext ok W u obs e.
  pose proof (ConstantGraph.closed_eq sem (signature ext) (rules ok) e) as eq.
  exact (proj2 (excludes (sorts u)) (proj1 (eq tau) (proj1 (observes obs)))).
Qed.
End Model.

Print Assumptions fibre_el.
Print Assumptions read_congr.
Print Assumptions signature.
Print Assumptions bind_valid.
Print Assumptions rules.
Print Assumptions separate.
