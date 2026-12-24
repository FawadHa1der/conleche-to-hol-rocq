(** One structural sweep closes bare aliases and contracts applications
    whose swept head is a lambda. Recurse under both binders. Further
    beta work exposed by substitution is left to subsequent sweeps. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import SafeBeta CallReader ReadSub ReadSubAlpha PrefixMatch
  PrefixMatchBridge PrefixMatchStream BodyTyping BodyOrder BodyConversion.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition contract f x :=
  match f with
  | ELam _ _ _ b => instantiate b x
  | _ => EApp f x
  end.

Fixpoint sweep ds ps e :=
  match e with
  | EConst _ _ => walk (length ds) ds ps e
  | EApp f x => contract (sweep ds ps f) (sweep ds ps x)
  | ELam n bi A b => ELam n bi (sweep ds ps A) (sweep ds ps b)
  | EPi n bi A b => EPi n bi (sweep ds ps A) (sweep ds ps b)
  | _ => e
  end.

(** Keep the first successful comparison. Budgets for this search
    are independent of the public checker's fuel. *)
Fixpoint meet k ds ps x y :=
  if expr_eqb x y then true else
  match k with
  | 0 => false
  | S j => meet j ds ps (sweep ds ps x) (sweep ds ps y)
  end.

Lemma direct k ds ps x y : expr_eqb x y = true -> meet k ds ps x y = true.
Proof. intro h. destruct k;cbn [meet]; now rewrite h. Qed.

Lemma more k j ds ps x y : k <= j -> meet k ds ps x y = true -> meet j ds ps x y = true.
Proof.
  revert j x y. induction k; intros [|j] x y le; try lia; cbn [meet];
    destruct (expr_eqb x y); try discriminate; auto. apply IHk. lia.
Qed.

Section Certified.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E).
Let U := length ps.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma beta d G f x F X T :
  read ps d f = Some F -> read ps d x = Some X ->
  VCtxWF E U G -> VHasType E U G (VApp F X) T ->
  exists y, read ps d (contract f x) = Some y /\ VIsDefEq E U G (VApp F X) y T.
Proof.
  intros p q g ty. assert (fallback : read ps d (EApp f x) = Some (VApp F X))
    by (cbn [read];now rewrite p,q).
  destruct f; try solve [exists (VApp F X);exact (conj fallback ty)].
  cbn [read] in p. destruct (read ps d f1) as [A|] eqn:r; [|discriminate].
  destruct (read ps (S d) f2) as [bod|] eqn:s; [|discriminate]. injection p as <-.
  exists (vinst0 bod X). split; [exact (read_instantiate s q)|].
  exact (@safe_beta E wf inj U G _ _ _ g (VPR_beta A (VParRed_refl bod) (VParRed_refl X)) ty).
Qed.

Lemma aliases d G e X T : read ps d e = Some X ->
  VCtxWF E U G -> VHasType E U G X T ->
  exists y, read ps d (walk (length ds) ds ps e) = Some y /\ VIsDefEq E U G X y T.
Proof.
  intros p g ty. destruct (@steps ds tr E ps formed state (length ds) G g e) as [h|[a [b [r [s eq]]]]].
  - rewrite <- h. now exists X.
  - pose proof (deepen (Nat.le_0_l d) r) as t. rewrite p in t. injection t as <-.
    exists b. split; [exact (deepen (Nat.le_0_l d) s)|exact (VIsDefEqU_of_l wf inj g eq ty)].
Qed.

Theorem sweep_sound e : forall d G X T,
  read ps d e = Some X -> VCtxWF E U G -> VHasType E U G X T ->
  exists Y, read ps d (sweep ds ps e) = Some Y /\ VIsDefEq E U G X Y T.
Proof.
  induction e; intros d G X T p g ty;
    try solve [cbn [read] in p; discriminate | exists X; exact (conj p ty)].
  - exact (aliases p g ty).
  - cbn [read] in p.
    destruct (read ps d e1) as [F|] eqn:r; [|discriminate].
    destruct (read ps d e2) as [A|] eqn:s; [|discriminate]. injection p as <-.
    destruct (VHasType_app_inv wf g ty) as [D [B [fn arg]]].
    destruct (IHe1 _ _ _ _ r g fn) as [f [rf hf]].
    destruct (IHe2 _ _ _ _ s g arg) as [a [ra ha]].
    pose proof (VIsDefEq_trans_l wf inj g ty (VDF_appDF hf ha)) as eq.
    destruct (beta rf ra g (VIsDefEq_refl_r eq)) as [y [q h]].
    exists y. exact (conj q (VDF_trans eq h)).
  - cbn [read] in p.
    destruct (read ps d e1) as [A|] eqn:r; [|discriminate].
    destruct (read ps (S d) e2) as [B|] eqn:s; [|discriminate]. injection p as <-.
    destruct (VHasType_lam_inv wf g ty) as [[u dom] [bt body]].
    destruct (IHe1 _ _ _ _ r g dom) as [a' [ra ha]].
    destruct (IHe2 _ _ _ _ s (vctx_cons g dom) body) as [b' [rb hb]].
    exists (VLam a' b'). split; [cbn [sweep read]; now rewrite ra,rb|].
    exact (VIsDefEq_trans_l wf inj g ty (VDF_lamDF ha hb)).
  - cbn [read] in p.
    destruct (read ps d e1) as [A|] eqn:r; [|discriminate].
    destruct (read ps (S d) e2) as [B|] eqn:s; [|discriminate]. injection p as <-.
    destruct (VHasType_forallE_inv wf ty) as [[u dom] [v cod]].
    destruct (IHe1 _ _ _ _ r g dom) as [a' [ra ha]].
    destruct (IHe2 _ _ _ _ s (vctx_cons g dom) cod) as [b' [rb hb]].
    exists (VForallE a' b'). split; [cbn [sweep read]; now rewrite ra,rb|].
    exact (VIsDefEq_trans_l wf inj g ty (VDF_forallEDF ha hb)).
Qed.

Theorem compare_sound k d G x y X Y A B :
  VCtxWF E U G -> read ps d x = Some X -> read ps d y = Some Y ->
  VHasType E U G X A -> VHasType E U G Y B ->
  meet k ds ps x y = true -> VIsDefEq E U G X Y A.
Proof.
  intros g. revert x y X Y. induction k as [|k ih];
    intros x y X Y r s tx ty h; cbn [meet] in h;
    destruct (expr_eqb x y) eqn:cmp; try discriminate;
    try solve [rewrite (read_eqb r cmp) in s; injection s as <-;exact tx].
  destruct (sweep_sound r g tx) as [x' [a p]].
  destruct (sweep_sound s g ty) as [y' [b q]].
  pose proof (ih _ _ _ _ a b (VIsDefEq_refl_r p) (VIsDefEq_refl_r q) h) as eq.
  exact (VIsDefEq_trans_l wf inj g (VDF_trans p eq) (VDF_symm q)).
Qed.

Theorem transport k d G x y X Y t :
  VCtxWF E U G -> read ps d x = Some X -> read ps d y = Some Y ->
  VIsType E U G X -> VHasType E U G t Y ->
  meet k ds ps x y = true -> VHasType E U G t X.
Proof.
  intros g p q [i a] ty h. destruct (VIsDefEq_isType wf g ty) as [j b].
  exact (VDF_defeqDF (VDF_symm (compare_sound g p q a b h)) ty).
Qed.
End Certified.

Print Assumptions direct.
Print Assumptions more.
Print Assumptions beta.
Print Assumptions aliases.
Print Assumptions sweep_sound.
Print Assumptions compare_sound.
Print Assumptions transport.
