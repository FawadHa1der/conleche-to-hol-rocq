(** Commutation of the concrete and declarative universe substitutions
    throughout the expression reader. Parameters are looked up by first
    occurrence on both sides. The incoming universe vector must have
    exactly the declared arity. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader LimitGate PrefixMatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma params_ok ps n i : index_of_name ps n = Some i -> name_mem n ps = true.
Proof.
  unfold name_mem. revert i. induction ps as [|p ps ih]; intros i h; [discriminate|].
  cbn [index_of_name] in h. cbn [existsb].
  destruct (name_eqb n p); [reflexivity|].
  destruct (index_of_name ps n) as [j|] eqn:e; [exact (ih _ eq_refl)|discriminate].
Qed.

Lemma readable_level ps u v : vlevel_of_level ps u = Some v ->
  level_has_meta u = false /\ level_wf ps u = true.
Proof.
  revert v. induction u; intros v h; cbn [vlevel_of_level] in h;
    cbn [level_has_meta level_wf]; try discriminate.
  - auto.
  - destruct (vlevel_of_level ps u) as [x|]; [exact (IHu _ eq_refl)|discriminate].
  - destruct (vlevel_of_level ps u1), (vlevel_of_level ps u2); try discriminate.
    destruct (IHu1 _ eq_refl) as [-> ->]. destruct (IHu2 _ eq_refl) as [-> ->]. auto.
  - destruct (vlevel_of_level ps u1), (vlevel_of_level ps u2); try discriminate.
    destruct (IHu1 _ eq_refl) as [-> ->]. destruct (IHu2 _ eq_refl) as [-> ->]. auto.
  - destruct (index_of_name ps n) eqn:e; [exact (conj eq_refl (params_ok e))|discriminate].
Qed.

Lemma args_ok ps us ks : arguments ps us = Some ks ->
  check_levels ps us = Accept tt /\ length ks = length us /\
  Forall (vlevel_wf (length ps)) ks.
Proof.
  revert ks. induction us as [|u us ih]; intros ks h.
  - injection h as <-. repeat constructor.
  - cbn [arguments] in h.
    destruct (vlevel_of_level ps u) as [v|] eqn:uv; [|discriminate].
    destruct (arguments ps us) as [xs|]; [|discriminate]. injection h as <-.
    destruct (ih _ eq_refl) as [check [len ok]]. destruct (readable_level uv) as [x y].
    split; [cbn [check_levels check_level]; unfold check_level; now rewrite x,y|].
    split; [cbn; now rewrite len|constructor; [exact (@vlevel_of_level_wf ps u v uv)|exact ok]].
Qed.

Lemma checks_read ps us : check_levels ps us = Accept tt -> exists ks, arguments ps us = Some ks.
Proof.
  induction us as [|u us ih]; [intros; exists [];reflexivity|].
  cbn [check_levels]. destruct (check_level ps u) as [[]| |] eqn:p; try discriminate.
  intro h. destruct (ih h) as [ks q]. destruct (@check_level_sound_vlevel ps u p) as [v [e _]].
  exists (v::ks). cbn [arguments]. now rewrite e,q.
Qed.

Section Instance.
Context {ps qs:list name} {us:list level} {ks:list VLevel}
  (arity:length ps = length us) (args:arguments qs us = Some ks).

Lemma lookup_inst n i : index_of_name ps n = Some i ->
  vlevel_of_level qs (lookup_level ps us n) = Some (nth i ks VLZero).
Proof.
  revert i us ks arity args. induction ps as [|p rest ih]; [discriminate|].
  intros i [|u tail] vs len a h; [discriminate|].
  cbn [arguments] in a. destruct (vlevel_of_level qs u) eqn:x; [|discriminate].
  destruct (arguments qs tail) eqn:y; [|discriminate]. injection a as <-.
  cbn [lookup_level]. rewrite name_eqb_sym. cbn [index_of_name] in h.
  destruct (name_eqb n p); [injection h as <-;exact x|].
  destruct (index_of_name rest n) eqn:e; [|discriminate]. injection h as <-.
  exact (ih _ _ _ (Nat.succ_inj _ _ len) y eq_refl).
Qed.

Lemma level_inst u v : vlevel_of_level ps u = Some v ->
  vlevel_of_level qs (subst_level ps us u) = Some (vlevel_inst ks v).
Proof.
  revert v. induction u; intros v h; cbn [vlevel_of_level] in h;
    cbn [subst_level vlevel_of_level]; try discriminate.
  - now injection h as <-.
  - destruct (vlevel_of_level ps u); [|discriminate].
    injection h as <-. now rewrite (IHu _ eq_refl).
  - destruct (vlevel_of_level ps u1), (vlevel_of_level ps u2); try discriminate.
    injection h as <-. now rewrite (IHu1 _ eq_refl), (IHu2 _ eq_refl).
  - destruct (vlevel_of_level ps u1), (vlevel_of_level ps u2); try discriminate.
    injection h as <-. now rewrite (IHu1 _ eq_refl), (IHu2 _ eq_refl).
  - destruct (index_of_name ps n) eqn:e; [|discriminate].
    injection h as <-. exact (lookup_inst e).
Qed.

Lemma levels_inst xs ys : arguments ps xs = Some ys ->
  arguments qs (map (subst_level ps us) xs) = Some (map (vlevel_inst ks) ys).
Proof.
  revert ys. induction xs as [|x xs ih]; intros ys h.
  - now injection h as <-.
  - cbn [arguments] in h.
    destruct (vlevel_of_level ps x) eqn:e; [|discriminate].
    destruct (arguments ps xs); [|discriminate].
    injection h as <-. cbn [map arguments]. now rewrite (level_inst e),(ih _ eq_refl).
Qed.

Theorem read_subst e k t : read ps k e = Some t ->
  read qs k (subst_levels ps us e) = Some (vinstL ks t).
Proof.
  revert k t. induction e; intros k t h; cbn [read] in h; try discriminate;
    cbn [subst_levels read].
  - destruct (n <? k); [now injection h as <-|discriminate].
  - destruct (vlevel_of_level ps l) eqn:e; [|discriminate].
    injection h as <-. now rewrite (level_inst e).
  - destruct (arguments ps l) eqn:e; [|discriminate].
    injection h as <-. now rewrite (levels_inst e).
  - destruct (read ps k e1) eqn:x; [|discriminate].
    destruct (read ps k e2) eqn:y; [|discriminate].
    injection h as <-. now rewrite (IHe1 _ _ x), (IHe2 _ _ y).
  - destruct (read ps k e1) eqn:x; [|discriminate].
    destruct (read ps (S k) e2) eqn:y; [|discriminate].
    injection h as <-. now rewrite (IHe1 _ _ x), (IHe2 _ _ y).
  - destruct (read ps k e1) eqn:x; [|discriminate].
    destruct (read ps (S k) e2) eqn:y; [|discriminate].
    injection h as <-. now rewrite (IHe1 _ _ x), (IHe2 _ _ y).
Qed.
End Instance.

Definition ordinary d :=
  match decl_kind_of d with
  | DUnsupported | DUnsafe _ | DPartial => False
  | _ => True
  end.

Lemma get_iff ds ps n us d : get_constant ds ps n us = Accept d <->
  find_decl n ds = Some d /\ ordinary d /\
  length (decl_params d) = length us /\ check_levels ps us = Accept tt.
Proof.
  unfold get_constant. destruct (find_decl n ds) as [a|]; [|intuition discriminate].
  split.
  - destruct (decl_kind_of a) eqn:k; try discriminate;
      destruct (Nat.eqb (length (decl_params a)) (length us)) eqn:arith;
      try discriminate; cbn [require Syntax.bind];
      destruct (check_levels ps us) as [[]| |] eqn:ok; try discriminate;
      injection 1 as <-; unfold ordinary; rewrite k;
      apply Nat.eqb_eq in arith; auto.
  - intros [e [ok [len chk]]]. injection e as ->.
    unfold ordinary in ok. rewrite len, Nat.eqb_refl, chk.
    destruct (decl_kind_of d); try contradiction; reflexivity.
Qed.

Lemma infer_iff ds ps g n us ty fuel :
  infer fuel ds ps g (EConst n us) = Accept ty <->
  0 < fuel /\ exists d, get_constant ds ps n us = Accept d /\
    ty = instantiate_levels (decl_params d) us (decl_type d).
Proof.
  destruct fuel as [|fuel]; [split;[discriminate|intros [bad _]; inversion bad]|].
  change (infer (S fuel) ds ps g (EConst n us)) with (Syntax.bind (get_constant ds ps n us) (fun d =>
    Accept (instantiate_levels (decl_params d) us (decl_type d)))).
  destruct (get_constant ds ps n us) as [x| |]; split;
    try discriminate; try solve [intros [_ [o [bad _]]]; discriminate].
  - injection 1 as <-. split; [apply Nat.lt_0_succ|now exists x].
  - intros [_ [d [eq ->]]]. injection eq as <-. reflexivity.
Qed.

Lemma lookup_type ds E n d c : corresponds ds E ->
  find_decl n ds = Some d -> venv_constants E n = Some c ->
  vc_uvars c = length (decl_params d) /\
  read (decl_params d) 0 (decl_type d) = Some (vc_type c).
Proof.
  intros rel found exists_c. pose proof (all_types rel n) as sig.
  unfold signature_at in sig. rewrite found,exists_c in sig.
  unfold signature in sig. destruct (read (decl_params d) 0 (decl_type d)) eqn:h;
    [|discriminate]. injection sig as <- _. auto.
Qed.

Theorem infer_constant ds E ps g n us ty fuel :
  corresponds ds E -> infer fuel ds ps g (EConst n us) = Accept ty ->
  exists x T, read ps 0 (EConst n us) = Some x /\ read ps 0 ty = Some T /\
    forall G, VHasType E (length ps) G x T.
Proof.
  intros rel h. apply infer_iff in h as [_ [d [ok ->]]].
  apply get_iff in ok as [find [_ [len chk]]].
  destruct (venv_constants E n) as [c|] eqn:e.
  - destruct (lookup_type rel find e) as [l r].
    destruct (checks_read chk) as [ks a]. destruct (args_ok a) as [_ [k wf]].
    exists (VConst n ks),(vinstL ks (vc_type c)).
    split; [cbn [read]; now rewrite a|]. split.
    + rewrite instantiate_levels_correct. exact (read_subst len a r).
    + intro G. eapply VHasType_const; [exact e|exact wf|now rewrite l,k].
  - rewrite (proj2 (all_names rel n) e) in find. discriminate.
Qed.

(** Completeness needs the permission check because a declaration
    marked unsafe can still have a readable signature. *)
Theorem constant_exact ds E ps g G n us fuel :
  corresponds ds E -> Forall ordinary ds -> VEnvWF E -> VCtxWF E (length ps) G ->
  ((exists ty, infer fuel ds ps g (EConst n us) = Accept ty) <->
   0 < fuel /\ exists x, read ps 0 (EConst n us) = Some x /\ VExprWF E (length ps) G x).
Proof.
  intros rel roles wf wg. split.
  - intros [ty h]. destruct (infer_constant rel h) as (x & T & r & t & typed).
    split; [exact (proj1 (proj1 (infer_iff _ _ _ _ _ _ _) h))|].
    exists x. split; [exact r|exists T;apply typed].
  - intros [enough [x [rx typed]]]. cbn [read] in rx.
    destruct (arguments ps us) as [ks|] eqn:a; [|discriminate]. injection rx as <-.
    destruct (VExprWF_const_inv wf wg typed) as [c [e [_ k]]].
    destruct (find_decl n ds) as [d|] eqn:f.
    + destruct (lookup_type rel f e) as [l _]. destruct (args_ok a) as [chk [len _]].
      exists (instantiate_levels (decl_params d) us (decl_type d)).
      apply infer_iff. split; [exact enough|]. exists d. split; [|reflexivity].
      apply get_iff. split; [exact f|]. split.
      * apply (proj1 (Forall_forall _ _) roles d (proj1 (lookup f))).
      * rewrite <- l, <- k, len. auto.
    + rewrite (proj1 (all_names rel n) f) in e. discriminate.
Qed.

Print Assumptions params_ok.
Print Assumptions readable_level.
Print Assumptions args_ok.
Print Assumptions checks_read.
Print Assumptions lookup_inst.
Print Assumptions level_inst.
Print Assumptions levels_inst.
Print Assumptions read_subst.
Print Assumptions get_iff.
Print Assumptions infer_iff.
Print Assumptions lookup_type.
Print Assumptions infer_constant.
Print Assumptions constant_exact.
