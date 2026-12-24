(** At any zero-preserving block the selector token remains visible
    in B at every positive valuation, even in the presence of the
    whole collection of recursor equations. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StrengthClosed ErasedRank GenericRank Spectrum PureMoreTrace
  PureMoreSchedule PropSelectors LimitDecl LimitHistory LimitTelescope LimitDependent
  ConstantGraph FibreRec FibreSound FibreBound FibreLevel JoinLevel MultiDecl MultiSpectrum
  MultiGraph MultiProgram MultiProbe.
From Joint Require DualReader SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Model.
Context {rs:list entry} (ok:valid rs) (ls:list nat).
Let E := world rs.
Let sorts := DualReader.sorts ls.

Definition watch n us :=
  if name_eqb n nameB then marked (sorts (hd VLZero us)) else @image sorts rs n us.

Lemma watch_rec n v u : In (n,v) rs ->
  watch n [u] = rec (sorts u) (sorts (vlevel_inst [u] v)).
Proof.
  intro m. unfold watch. destruct (name_eqb n nameB) eqn:x.
  - apply name_eqb_eq in x. subst n. pose proof (known ok m) as clash.
    rewrite (knowsB (base ok)) in clash. discriminate.
  - exact (@at_rec _ rs ok _ _ _ m).
Qed.

Lemma watch_sig : ConstantGraph.signature sorts watch E.
Proof.
  intros W c ci us vs look _ _ len eq s.
  pose proof (@MultiGraph.lookup rs ok c ci look) as kind.
  assert (one : vc_uvars ci = 1) by
    (destruct kind as [[_ ->]|[[_ ->]|[[_ ->]|[v [_ ->]]]]]; reflexivity).
  rewrite one in len. destruct us as [|u [|t us]]; try discriminate.
  inversion eq as [|x y l k e tail]; subst. split.
  - unfold watch, image, sorts, DualReader.sorts. cbn [hd].
    rewrite (e ls), (vlevel_inst_congr
      (Forall2_cons u y e (Forall2_nil _)) (vlevel_equiv_refl (target (world rs) c)) ls).
    apply eqv_refl.
  - destruct kind as [[-> ->]|[[-> ->]|[[-> ->]|[v [m ->]]]]].
    + change (El (pi (T (sorts u)) (fun _ => sorts VLZero)) (marked (sorts u))).
      apply lam_el; [exact DualReader.probe_cont|]. intros. apply DualReader.probe_el.
    + apply SparseSound.empty_el.
    + apply SparseSound.empty_el.
    + rewrite (watch_rec u m). exact (rec_in (sorts u) (sorts (vlevel_inst [u] v))).
Qed.

Lemma tracks_zero v : ~ starts v -> tracks sorts v.
Proof.
  intros fixed u. destruct (Nat.eq_dec (vlevel_eval ls u) 0) as [z|pos].
  - right. unfold Graph.thin, sorts, DualReader.sorts. rewrite vlevel_inst_eval.
    cbn [map]. rewrite z. intros A x y. apply u_thin. unfold starts in fixed. lia.
  - left. apply observes_cut. lia.
Qed.

Lemma bind_valid G A x y b :
  ConstantGraph.Valid sorts watch (A::G) x y b ->
  ConstantGraph.Valid sorts watch G (VLam A x) (VLam A y) (VForallE A b).
Proof.
  intros a s g. cbn [ConstantGraph.denote]. split.
  - eapply lam_congr; [apply eqv_refl| |apply ConstantGraph.denote_cont].
    intros z t. exact (proj1 (a _ (ConstantGraph.extend g t))).
  - apply lam_el; [apply ConstantGraph.denote_cont|].
    intros z t. exact (proj2 (a _ (ConstantGraph.extend g t))).
Qed.

Theorem watch_rules : ~ begins rs ->
  ConstantGraph.rules sorts watch E.
Proof.
  intros all W G df ks h _ len.
  destruct (proj1 (added_rules (adds_induct (installed ok)) df) h) as [m|bad];
    [|contradiction].
  apply in_flat_map in m. destruct m as [[n v] [key d]].
  assert (good : tracks sorts v).
  { apply tracks_zero. intro p. apply all. exists v.
    exact (conj (in_map (@snd name VLevel) _ _ key) p). }
  destruct d as [<-|[<-|[]]]; destruct ks as [|u [|t ks]]; try discriminate;
    apply bind_valid; apply bind_valid; apply bind_valid;
    intros s [[[g m] x] y];
    set (S := sorts u); set (H := sorts (vlevel_inst [u] v));
    change (El (MultiProbe.motive S H) (s 2)) in m;
    change (El (fib (s 2) (P S) emp) (s 1)) in x;
    change (El (fib (s 2) (Q S) emp) (s 0)) in y;
    cbn [equation vdf_lhs bind vinstL ConstantGraph.denote branch spine map fst snd vlevel_inst a nth];
    rewrite (watch_rec u key); apply motive_in in m.
  - pose proof (eqv_trans (rec_beta m x y (P_el S) (SparseSound.empty_el _))
      (@pick_left S H _ (s 1) (s 0) (good u) (fibre_el m (P_el S)) x)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) x)).
  - pose proof (eqv_trans (rec_beta m x y (Q_el S) (SparseSound.empty_el _))
      (@pick_right S H _ (s 1) (s 0) (good u) (fibre_el m (Q_el S)) y)) as e.
    exact (conj e (El_congr (eqv_refl _) (eqv_sym e) y)).
Qed.

End Model.

Section Reflection.
Context {rs:list entry} (ok:valid rs).
Let E := world rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma path_index W G u : ~ begins rs ->
  cast_path E W G (lTy u) (rTy u) -> vlevel_equiv u VLZero.
Proof.
  intros stay path ls. destruct (Nat.eq_dec (vlevel_eval ls u) 0) as [z|nz]; [exact z|].
  set (den := ConstantGraph.denote (DualReader.sorts ls) (@watch rs ls) (fun _ _ => False)).
  assert (respect : forall A B, cast_path E W G A B -> eqv (den A) (den B)).
  { induction 1 as [A B l h|A B C _ ih _ jh].
    - exact (ConstantGraph.closed_eq (DualReader.sem ls) (watch_sig ok ls)
        (@watch_rules rs ok ls stay) (ex_intro _ _ h)).
    - exact (eqv_trans ih jh). }
  pose proof (respect _ _ path) as e. set (S := DualReader.sorts ls u).
  change (eqv (app (marked S) (P S)) (app (marked S) (Q S))) in e.
  pose proof (eqv_trans (eqv_sym (beta DualReader.probe_cont (P_el S)))
    (eqv_trans e (beta DualReader.probe_cont (Q_el S)))) as test.
  pose proof (@observes_cut 0 (vlevel_eval ls u) ltac:(lia)) as obs.
  exact (False_rect _ (proj2 (excludes S)
    (proj2 (proj1 (test atom) (conj eq_refl (proj1 (observes obs))))))).
Qed.

Lemma starts_dec : {begins rs} + {~ begins rs}.
Proof.
  destruct (Nat.eq_dec (vlevel_eval [0] (peak rs)) 0) as [e|p].
  - right. intro h. pose proof (proj2 (combined_starts _) h) as pos.
    unfold starts, peak in *. lia.
  - left. apply (proj1 (combined_starts _)). unfold starts, peak in *. lia.
Defined.

Context {W:nat} {G:list VExpr} {u:VLevel} (g:VCtxWF E W G) (wu:vlevel_wf W u).

Lemma equality : begins rs \/ vlevel_equiv u VLZero ->
  VIsDefEq E W G (lTy u) (rTy u) (VSort VLZero).
Proof.
  pose proof (@LimitHistory.family_type E (knowsB (base ok)) W u wu G) as f.
  intros [start|z].
  - pose proof (proj1 (prop_selector_test wf) (proj2 (selectors_exact ok) start)) as prop.
    destruct (@SelectorTheory.selector_at_wf E W u wu) as [p [q _]].
    exact (prop W G _ _ g (VHasType_app f (VIsDefEq_weak0 G (VEnvWF_closed wf) p))
      (VHasType_app f (VIsDefEq_weak0 G (VEnvWF_closed wf) q))).
  - pose proof (proj2 (projections_iff wf wu) (@erased_zero E W u z)) as p.
    exact (VDF_appDF f (VIsDefEq_weak0 G (VEnvWF_closed wf) p)).
Qed.

Theorem path_exact :
  cast_path E W G (lTy u) (rTy u) <-> begins rs \/ vlevel_equiv u VLZero.
Proof.
  split; [|intro h;exact (cast_edge (equality h))].
  intro p. destruct starts_dec as [h|h]; [now left|right; exact (path_index h p)].
Qed.

Theorem crossed_constructor :
  VHasType E W G (LimitDecl.L u) (rTy u) <-> begins rs \/ vlevel_equiv u VLZero.
Proof.
  split.
  - intro t. apply path_exact.
    destruct (peel_cast wf g (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf g t))))
      as [S [core p]].
    unfold LimitDecl.L in core. inversion core; subst.
    match goal with h: venv_constants _ nameL = Some _ |- _ =>
      rewrite (knowsL (base ok)) in h; injection h as <- end.
    exact p.
  - intro h. exact (VDF_defeqDF (equality h)
      (@VHasType_const E W G nameL _ [u] (knowsL (base ok))
        (Forall_cons u wu (Forall_nil _)) eq_refl)).
Qed.
End Reflection.

Print Assumptions watch_rec.
Print Assumptions watch_sig.
Print Assumptions tracks_zero.
Print Assumptions bind_valid.
Print Assumptions watch_rules.
Print Assumptions path_index.
Print Assumptions starts_dec.
Print Assumptions equality.
Print Assumptions path_exact.
Print Assumptions crossed_constructor.
