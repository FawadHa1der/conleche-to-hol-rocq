(** One interpretation for all the recursors in a block. Read the motive
    level of a recursor from its installed signature. Neither the order
    of installation nor the size of the list enters the interpretation. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import GenericRank Spectrum Unbounded StratClosed
  PureMoreTrace PureMoreSchedule LimitDecl LimitTelescope LimitDependent
  ConstantGraph FibreRec FibreSound FibreBound Eventual MultiDecl.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition target E n :=
  match venv_constants E n with
  | Some ci =>
    match vc_type ci with
    | VForallE (VForallE _ (VForallE _ (VSort v))) _ => v
    | _ => VLZero
    end
  | None => VLZero
  end.

Section Model.
Context (sorts:VLevel -> Val) {rs:list entry} (ok:valid rs).
Let E := world rs.

Definition image n us :=
  let u := hd VLZero us in
  if name_eqb n nameB then family (sorts u)
  else if name_eqb n nameL then emp
  else if name_eqb n nameR then emp
  else rec (sorts u) (sorts (vlevel_inst [u] (target E n))).

Lemma at_rec n v u : In (n,v) rs ->
  image n [u] = rec (sorts u) (sorts (vlevel_inst [u] v)).
Proof.
  intro m. pose proof (known ok m) as h. pose proof (base ok) as b.
  unfold image, target, E. rewrite h.
  destruct (name_eqb n nameB) eqn:x.
  - apply name_eqb_eq in x. subst n. rewrite (knowsB b) in h. discriminate.
  - destruct (name_eqb n nameL) eqn:y.
    + apply name_eqb_eq in y. subst n. rewrite (knowsL b) in h. discriminate.
    + destruct (name_eqb n nameR) eqn:z; [|reflexivity].
      apply name_eqb_eq in z. subst n. rewrite (knowsR b) in h. discriminate.
Qed.

Lemma lookup n ci : venv_constants E n = Some ci ->
  (n = nameB /\ ci = vcv_const bVal) \/ (n = nameL /\ ci = vcv_const lVal) \/
  (n = nameR /\ ci = vcv_const rVal) \/
  exists v, In (n,v) rs /\ ci = vcv_const (recVal v).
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
  assert (one : vc_uvars ci = 1) by
    (destruct kind as [[_ ->]|[[_ ->]|[[_ ->]|[v [_ ->]]]]]; reflexivity).
  rewrite one in len. destruct us as [|u [|t us]]; try discriminate.
  inversion eq as [|x y l k e tail]; subst. split.
  - unfold image. cbn [hd]. rewrite (h u y e), (h _ _ (vlevel_inst_congr
      (Forall2_cons u y e (Forall2_nil _)) (vlevel_equiv_refl (target E c)))).
    apply eqv_refl.
  - destruct kind as [[-> ->]|[[-> ->]|[[-> ->]|[v [m ->]]]]].
    + change (El (pi (T (sorts u)) (fun _ => sorts VLZero)) (family (sorts u))).
      apply lam_el; [exact (@regular_cont _ (fun _ => emp) (regular_fixed emp))|].
      intros. apply SparseSound.empty_el.
    + apply SparseSound.empty_el.
    + apply SparseSound.empty_el.
    + rewrite (at_rec u m). exact (rec_el (sorts u) (sorts (vlevel_inst [u] v))).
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

Theorem rules : (forall v, In v (levels rs) -> tracks sorts v) ->
  ConstantGraph.rules sorts image E.
Proof.
  intros all W G df ks h _ len.
  destruct (proj1 (added_rules (adds_induct (installed ok)) df) h) as [m|bad];
    [|contradiction].
  apply in_flat_map in m. destruct m as [[n v] [key d]].
  pose proof (all _ (in_map (@snd name VLevel) _ _ key)) as good.
  destruct d as [<-|[<-|[]]]; destruct ks as [|u [|t ks]]; try discriminate;
    apply bind_valid; apply bind_valid; apply bind_valid;
    intros s [[[g m] x] y];
    set (S := sorts u); set (H := sorts (vlevel_inst [u] v));
    change (El (mot S H) (s 2)) in m;
    change (El (fib (s 2) (P S) emp) (s 1)) in x;
    change (El (fib (s 2) (Q S) emp) (s 0)) in y;
    cbn [equation vdf_lhs bind vinstL ConstantGraph.denote branch spine map fst snd vlevel_inst a nth];
    rewrite (at_rec u key).
  - pose proof (eqv_trans (rec_beta m x y (P_el S) (SparseSound.empty_el _))
      (@pick_left S H _ (s 1) (s 0) (good u) (fibre_el m (P_el S)) x)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) x)).
  - pose proof (eqv_trans (rec_beta m x y (Q_el S) (SparseSound.empty_el _))
      (@pick_right S H _ (s 1) (s 0) (good u) (fibre_el m (Q_el S)) y)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) y)).
Qed.

Theorem separate : Graph.Hierarchy sorts ->
  (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  (forall v, In v (levels rs) -> tracks sorts v) -> forall W u, D (sorts u) (ty atom) ->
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
