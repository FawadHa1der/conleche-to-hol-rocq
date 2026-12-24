(** Model for shared selector and motive parameters. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel TypingLemmas EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank Spectrum Unbounded StratClosed
  PureMoreTrace PureMoreSchedule LimitDecl LimitTelescope LimitDependent
  ConstantGraph FibreRec FibreSound FibreBound Eventual MultiDecl MultiGraph FlexDecl SharedDecl.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition follows (sorts:VLevel -> Val) q v :=
  forall us,
    D (sorts (vlevel_inst us q)) (ty atom) \/ Graph.thin sorts (vlevel_inst us v).

Section Model.
Context (sorts:VLevel -> Val) {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.

Definition image n us :=
  let u := hd VLZero us in
  if name_eqb n nameB then family (sorts u)
  else if name_eqb n nameL then emp
  else if name_eqb n nameR then emp
  else rec (sorts (vlevel_inst us (J n))) (sorts (vlevel_inst us (target E n))).

Lemma at_rec n v us : In (n,v) rs ->
  image n us = rec (sorts (vlevel_inst us (J n))) (sorts (vlevel_inst us v)).
Proof.
  intro m. pose proof (known ok m) as h.
  unfold image,target,E. rewrite h.
  destruct (name_eqb n nameB) eqn:x.
  - apply name_eqb_eq in x. subst n. rewrite (knowsB (base ok)) in h.
    destruct (K nameB); discriminate.
  - destruct (name_eqb n nameL) eqn:y.
    + apply name_eqb_eq in y. subst n. rewrite (knowsL (base ok)) in h.
      destruct (K nameL); discriminate.
    + destruct (name_eqb n nameR) eqn:z; [|reflexivity].
      apply name_eqb_eq in z. subst n. rewrite (knowsR (base ok)) in h.
      destruct (K nameR); discriminate.
Qed.

Lemma lookup n ci : venv_constants E n = Some ci ->
  (n = nameB /\ ci = vcv_const bVal) \/ (n = nameL /\ ci = vcv_const lVal) \/
  (n = nameR /\ ci = vcv_const rVal) \/
  exists v, In (n,v) rs /\ ci = vcv_const (spec n (K n) (J n) v).
Proof.
  intro h. destruct (proj1 (added_constants (adds_induct (installed ok))
    (Build_VConstVal ci n)) h) as [m|bad]; [|discriminate].
  destruct m as [p|[p|[p|p]]].
  - left. inversion p. auto.
  - right. left. inversion p. auto.
  - right. right. left. inversion p. auto.
  - apply in_map_iff in p. destruct p as [[c v] [e m]]. inversion e; subst.
    right. right. right. exists v. auto.
Qed.

Theorem signatures : (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  ConstantGraph.signature sorts image E.
Proof.
  intros h W c ci us vs look _ _ len eq s.
  pose proof (lookup look) as kind.
  destruct us as [|u us].
  { destruct kind as [[_ ->]|[[_ ->]|[[_ ->]|[v [_ ->]]]]]; discriminate. }
  inversion eq as [|x y l k e tail]; subst. split.
  - unfold image. cbn [hd]. rewrite (h u y e), (h _ _ (vlevel_inst_congr
      eq (vlevel_equiv_refl (target E c)))), (h _ _ (vlevel_inst_congr eq (vlevel_equiv_refl (J c)))). apply eqv_refl.
  - destruct kind as [[-> ->]|[[-> ->]|[[-> ->]|[v [m ->]]]]].
    + change (El (pi (T (sorts u)) (fun _ => sorts VLZero)) (family (sorts u))).
      apply lam_el; [exact (@regular_cont _ (fun _ => emp) (regular_fixed emp))|].
      intros. apply SparseSound.empty_el.
    + apply SparseSound.empty_el.
    + apply SparseSound.empty_el.
    + rewrite (at_rec (u::us) m). exact (rec_el (sorts (vlevel_inst (u::us) (J c))) (sorts (vlevel_inst (u::us) v))).
Qed.

Lemma bind_valid G A x y b :
  ConstantGraph.Valid sorts image (A::G) x y b ->
  ConstantGraph.Valid sorts image G (VLam A x) (VLam A y) (VForallE A b).
Proof.
  intros a s g. cbn [ConstantGraph.denote]. split.
  - eapply lam_congr; [apply eqv_refl| |apply ConstantGraph.denote_cont].
    intros z t. exact (proj1 (a _ (ConstantGraph.extend g t))).
  - apply lam_el; [apply ConstantGraph.denote_cont|].
    intros z t. exact (proj2 (a _ (ConstantGraph.extend g t))).
Qed.

Theorem rules : (forall n v, In (n,v) rs -> follows sorts (J n) v) ->
  ConstantGraph.rules sorts image E.
Proof.
  intros all W G df ks h _ len.
  destruct (proj1 (added_rules (adds_induct (installed ok)) df) h) as [m|bad];
    [|contradiction].
  apply in_flat_map in m. destruct m as [[n v] [key d]].
  pose proof (all n v key) as good.
  destruct d as [<-|[<-|[]]];
    change (length ks = S (K n)) in len;
    pose proof (good ks) as track;
    apply bind_valid; apply bind_valid; apply bind_valid;
    intros s [[[g m] x] y];
    set (S0 := sorts (vlevel_inst ks (J n))); set (H := sorts (vlevel_inst ks v));
    change (El (mot S0 H) (s 2)) in m;
    change (El (fib (s 2) (P S0) emp) (s 1)) in x;
    change (El (fib (s 2) (Q S0) emp) (s 0)) in y;
    cbn [equation vdf_lhs bind vinstL ConstantGraph.denote branch spine fst snd];
    rewrite (@map_vlevel_inst_params (S (K n)) ks len), (at_rec ks key).
  - pose proof (eqv_trans (rec_beta m x y (P_el S0) (SparseSound.empty_el _))
      (@pick_left S0 H _ (s 1) (s 0) track (fibre_el m (P_el S0)) x)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) x)).
  - pose proof (eqv_trans (rec_beta m x y (Q_el S0) (SparseSound.empty_el _))
      (@pick_right S0 H _ (s 1) (s 0) track (fibre_el m (Q_el S0)) y)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) y)).
Qed.

Theorem separate : Graph.Hierarchy sorts ->
  (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  (forall n v, In (n,v) rs -> follows sorts (J n) v) -> forall W u, D (sorts u) (ty atom) ->
  ~ VIsDefEqU E W [] (LimitDecl.P u) (LimitDecl.Q u).
Proof.
  intros sem ext tr W u obs e.
  pose proof (ConstantGraph.closed_eq sem (signatures ext) (rules tr) e) as eq.
  exact (proj2 (excludes (sorts u)) (proj1 (eq tau) (proj1 (observes obs)))).
Qed.
End Model.

Print Assumptions at_rec.
Print Assumptions lookup.
Print Assumptions signatures.
Print Assumptions bind_valid.
Print Assumptions rules.
Print Assumptions separate.
