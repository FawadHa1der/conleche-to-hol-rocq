(** Interpret the displayed field by the index supplied to the recursor.
    The family is constantly an inhabited proposition. The motive is
    still allowed to depend on both the index and the proof. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory.
From Joint Require Import Interpret Conservative IndexedDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Erase.
Definition family := VLam prop Closed.top.
Definition ctor := VLam prop Closed.point.
Definition dom := VApp family (VBVar 0).
Definition mot v := VForallE prop (VForallE dom (VSort v)).
Definition fibre_at w k x := fibre k (index w x) (VApp ctor x).
Definition step w k := VForallE prop (fibre_at w k (VBVar 0)).
Definition elim w v :=
  VLam (mot v) (VLam (step w 1)
    (VLam prop (VLam dom (VApp (VBVar 2) (VBVar 1))))).
Definition images w v c :=
  if name_eqb c nameF then elim w v
  else if name_eqb c nameC then ctor else family.

Lemma closed w v c : vclosed (images w v c).
Proof.
  unfold images. destruct (name_eqb c nameF), (name_eqb c nameC), w;
    cbn; repeat split; lia.
Qed.

Section Typing.
Context {F : VEnv} {U : nat}.

Lemma prop_wf G : VHasType F U G prop (VSort (VLSucc VLZero)).
Proof. exact (VHasType_sort F U G VLZero I). Qed.

Lemma family_wf G : VHasType F U G family (VForallE prop prop).
Proof. exact (VHasType_lam (prop_wf G) (Closed.top_wf F U _)). Qed.

Lemma unindex w G x :
  VHasType F U G x prop -> VIsDefEq F U G (index w x) x prop.
Proof.
  intro hx. destruct w; [|exact hx].
  pose proof (VDF_beta (@VHasType_bvar F U _ _ _ (VLookupZero prop G)) hx) as eq.
  change (VIsDefEq F U G (index true x) (vliftN 0 0 x) prop) in eq.
  now rewrite vliftN_zero in eq.
Qed.

Lemma ctor_body w G x : VHasType F U G x prop ->
  VHasType F U G Closed.point (VApp family (index w x)).
Proof.
  intro hx. exact (VDF_defeqDF
    (VDF_symm (VDF_beta (Closed.top_wf F U _) (VIsDefEq_refl_l (unindex w hx))))
    (Closed.point_wf F U G)).
Qed.

Lemma ctor_wf w G : VHasType F U G ctor
  (VForallE prop (VApp family (index w (VBVar 0)))).
Proof.
  exact (VHasType_lam (prop_wf G)
    (ctor_body w (@VHasType_bvar F U _ _ _ (VLookupZero prop G)))).
Qed.

Lemma make w G x : VHasType F U G x prop ->
  VHasType F U G (VApp ctor x) (VApp family (index w x)).
Proof.
  intro hx. pose proof (VHasType_app (ctor_wf w G) hx) as a.
  destruct w; cbn in a; now rewrite vliftN_zero in a.
Qed.

Lemma dom_wf G : VHasType F U (prop :: G) dom prop.
Proof.
  exact (VHasType_app (family_wf _)
    (@VHasType_bvar F U _ _ _ (VLookupZero prop G))).
Qed.

Lemma mot_wf v G : vlevel_wf U v ->
  VHasType F U G (mot v)
    (VSort (VLIMax (VLSucc VLZero) (VLIMax VLZero (VLSucc v)))).
Proof.
  intro hv. exact (VHasType_forallE (prop_wf G)
    (VHasType_forallE (dom_wf G) (VHasType_sort F U _ v hv))).
Qed.

Lemma apply_mot v G m x y :
  VHasType F U G m (mot v) -> VIsDefEq F U G x y prop ->
  VIsDefEq F U G (VApp m x) (VApp m y) (VForallE (VApp family x) (VSort v)).
Proof.
  intros hm xy. pose proof (VDF_appDF hm xy) as a.
  cbn in a. now rewrite vliftN_zero in a.
Qed.

Lemma step_wf w v G : VHasType F U (mot v :: G) (step w 1)
  (VSort (VLIMax (VLSucc VLZero) v)).
Proof.
  assert (m : VHasType F U (prop :: mot v :: G) (VBVar 1) (mot v))
    by (apply VDF_bvar; vlk).
  pose proof (@VHasType_bvar F U _ _ _ (VLookupZero prop (mot v :: G))) as x.
  exact (VHasType_forallE (prop_wf _)
    (VHasType_app (apply_mot m (VIsDefEq_refl_l (unindex w x))) (make w x))).
Qed.

(** Change both arguments of the motive. The index comparison is
    reflexivity or beta. Both proofs are compared at the left index. *)
Lemma fibre_eq w v G k x t :
  VHasType F U G (VBVar k) (mot v) -> VHasType F U G x prop ->
  VHasType F U G t (VApp family x) ->
  VIsDefEq F U G (fibre_at w k x) (fibre k x t) (VSort v).
Proof.
  intros m hx ht. pose proof (unindex w hx) as eq.
  exact (VDF_appDF (apply_mot m eq)
    (VDF_proofIrrel (VHasType_app (family_wf G) (VIsDefEq_refl_l eq))
      (make w hx) (VDF_defeqDF (VDF_symm (VDF_appDF (family_wf G) eq)) ht))).
Qed.

Lemma take w v G k j x t :
  VLookup G k (mot v) -> VLookup G j (step w (S k)) ->
  VHasType F U G x prop -> VHasType F U G t (VApp family x) ->
  VHasType F U G (VApp (VBVar j) x) (fibre k x t).
Proof.
  intros m n hx ht. refine (VDF_defeqDF (fibre_eq w (VDF_bvar m) hx ht) _).
  pose proof (VHasType_app (VDF_bvar n) hx) as a.
  destruct w; cbn in a; now rewrite vliftN_zero in a.
Qed.

Lemma elim_body w v G :
  VHasType F U (mot v :: G)
    (VLam (step w 1) (VLam prop (VLam dom (VApp (VBVar 2) (VBVar 1)))))
    (VForallE (step w 1) (VForallE prop
      (VForallE dom (fibre 3 (VBVar 1) (VBVar 0))))).
Proof.
  refine (VHasType_lam (step_wf w v G) (VHasType_lam (prop_wf _)
    (VHasType_lam (dom_wf _) _))).
  apply (take (w:=w) (v:=v)); [vlk|destruct w; vlk|apply VDF_bvar; vlk|apply VDF_bvar; vlk].
Qed.

Lemma elim_wf w v : vlevel_wf U v ->
  VHasType F U [] (elim w v) (interpret (images w v) (recTy w v)).
Proof.
  intro hv. destruct w; exact (VHasType_lam (mot_wf [] hv) (elim_body _ v [])).
Qed.

Definition ctx w v := [prop; step w 1; mot v].
Definition lhs w v := VApp (VApp (VApp (VApp (elim w v) (VBVar 2))
  (VBVar 1)) (index w (VBVar 0))) (VApp ctor (VBVar 0)).

(** Reduce the four applications to the minor at the constructor's
    index. In Wrapped the last conversion removes the identity redex.
    Use symmetry so the result type is the fibre in the rule. *)
Lemma compute w v :
  VIsDefEq F U (ctx w v) (lhs w v) branch (fibre_at w 2 (VBVar 0)).
Proof.
  set (G := ctx w v).
  assert (m : VHasType F U G (VBVar 2) (mot v)) by (apply VDF_bvar; unfold G, ctx; vlk).
  assert (n : VHasType F U G (VBVar 1) (step w 3))
    by (apply VDF_bvar; unfold G, ctx; destruct w; vlk).
  assert (x : VHasType F U G (VBVar 0) prop) by (apply VDF_bvar; unfold G, ctx; vlk).
  pose proof (unindex w x) as eq.
  pose proof (VIsDefEq_refl_l eq) as i.
  pose proof (make w x) as t.
  assert (b : VHasType F U (step w 3 :: G)
      (VLam prop (VLam dom (VApp (VBVar 2) (VBVar 1))))
      (VForallE prop (VForallE dom (fibre 5 (VBVar 1) (VBVar 0))))).
  { refine (VHasType_lam (prop_wf _) (VHasType_lam (dom_wf _) _)).
    apply (take (w:=w) (v:=v)); unfold G, ctx; destruct w; try apply VDF_bvar; vlk. }
  assert (c : VHasType F U (prop :: G)
      (VLam dom (VApp (VBVar 3) (VBVar 1)))
      (VForallE dom (fibre 4 (VBVar 1) (VBVar 0)))).
  { refine (VHasType_lam (dom_wf _) _).
    apply (take (w:=w) (v:=v)); unfold G, ctx; destruct w; try apply VDF_bvar; vlk. }
  assert (d : VHasType F U (VApp family (index w (VBVar 0)) :: G)
      (VApp (VBVar 2) (index w (VBVar 1)))
      (fibre 3 (index w (VBVar 1)) (VBVar 0))).
  { apply (take (w:=w) (v:=v)).
    - unfold G, ctx; vlk.
    - unfold G, ctx; destruct w; vlk.
    - apply VIsDefEq_refl_l with (e2:=VBVar 1). apply unindex. apply VDF_bvar; unfold G, ctx; vlk.
    - apply VDF_bvar; destruct w; vlk. }
  pose proof (VDF_beta (elim_body w v G) m) as r1.
  destruct w;
    pose proof (VDF_trans (VDF_appDF r1 n) (VDF_beta b n)) as r2;
    pose proof (VDF_trans (VDF_appDF r2 i) (VDF_beta c i)) as r3;
    pose proof (VDF_trans (VDF_appDF r3 t) (VDF_beta d t)) as r4;
    exact (VDF_trans r4 (VDF_symm (VDF_appDF n (VDF_symm eq)))).
Qed.

Lemma iota w v : vlevel_wf U v ->
  VIsDefEq F U [] (interpret (images w v) (bind w v (call w U)))
    (interpret (images w v) (bind w v branch))
    (interpret (images w v) (prod w v (result w 2))).
Proof.
  intro hv. pose proof (proj1 (VIsDefEq_levelWF (elim_wf w hv) I)) as scope.
  cbn [bind call interpret].
  change (images w v nameF) with (elim w v).
  rewrite (vinstL_params scope).
  pose proof (VDF_lamDF (mot_wf [] hv)
    (VDF_lamDF (step_wf w v []) (VDF_lamDF (prop_wf _) (compute w v)))) as out.
  destruct w; exact out.
Qed.
End Typing.

Lemma signatures w E F U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some E ->
  realizes E F (images w v).
Proof.
  intros hv add c ci h. cbn in add. inversion add; subst E.
  change ((if name_eqb c nameF then Some (fSig w U v)
    else if name_eqb c nameC then Some (cSig w)
    else if name_eqb c nameB then Some bSig else None) = Some ci) in h.
  destruct (name_eqb c nameF) eqn:f.
  - inversion h; subst ci. apply name_eqb_eq in f. subst c. exact (elim_wf w hv).
  - destruct (name_eqb c nameC) eqn:k.
    + inversion h; subst ci. apply name_eqb_eq in k. subst c.
      pose proof (@ctor_wf F 0 w []) as typed. destruct w; exact typed.
    + destruct (name_eqb c nameB) eqn:b; [|discriminate].
      inversion h; subst ci. apply name_eqb_eq in b. subst c. exact (@family_wf F 0 []).
Qed.

Lemma rules w E F U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some E ->
  realizes_rules E F (images w v).
Proof.
  intros hv add. cbn in add. inversion add; subst E. intros df [->|[]].
  exact (iota w hv).
Qed.
End Erase.

(** No restriction on constants in derivations, contexts, or conclusions.
    The translation specializes universe parameters at each occurrence. *)
Theorem interpret_indexed {w U v E F} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some E ->
  VEnvWF F -> forall W G x y T, VIsDefEq E W G x y T ->
  let tr := interpret (Erase.images w v) in
  VIsDefEq F W (map tr G) (tr x) (tr y) (tr T).
Proof.
  intros hv add wf.
  exact (@interpret_judgment _ (Erase.closed w v) E F wf
    (Erase.signatures F hv add) (Erase.rules F hv add)).
Qed.

(** A constant-free conclusion in a constant-free context is unchanged,
    even if the derivation uses the new constants and computation rule. *)
Theorem indexed_pure {w U v E} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some E ->
  PureInclusion E venv_empty.
Proof.
  intros hv add W G x y T hg hx hy ht eq.
  pose proof (interpret_indexed hv add VEnvWF_empty eq) as out.
  cbn zeta in out.
  rewrite (interpret_ctx_free _ hg), (interpret_free _ hx), (interpret_free _ hy),
    (interpret_free _ ht) in out. exact out.
Qed.

Print Assumptions Erase.closed.
Print Assumptions Erase.prop_wf.
Print Assumptions Erase.family_wf.
Print Assumptions Erase.unindex.
Print Assumptions Erase.ctor_body.
Print Assumptions Erase.ctor_wf.
Print Assumptions Erase.make.
Print Assumptions Erase.dom_wf.
Print Assumptions Erase.mot_wf.
Print Assumptions Erase.apply_mot.
Print Assumptions Erase.step_wf.
Print Assumptions Erase.fibre_eq.
Print Assumptions Erase.take.
Print Assumptions Erase.elim_body.
Print Assumptions Erase.elim_wf.
Print Assumptions Erase.compute.
Print Assumptions Erase.iota.
Print Assumptions Erase.signatures.
Print Assumptions Erase.rules.
Print Assumptions interpret_indexed.
Print Assumptions indexed_pure.
