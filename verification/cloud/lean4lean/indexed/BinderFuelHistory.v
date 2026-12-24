(** Reconstruct a declarative history for every accepted body, including
    nontrivial comparisons below arbitrarily many binders. The proof uses
    the actual three declarations in env, the alias walk and beta at Prop.
    It does not assume a general soundness theorem for defeq. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Primitives Declarations
  SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import PureMoreTrace CallReader SingletonBridge PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream PrefixMatchDelta ReadSubAlpha
  BodyTyping BodyAdmission BodyStream BodyOrder BodyConversion
  Singleton LimitDecl LimitGate BodyChecks BodyConvertedChecks
  BodyCalc BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition vprop := VSort VLZero.
Definition decoded := read [alpha] 0.

Section History.
Context {tr : list VDecl} {A : VEnv} (state : certified env tr A) (formed : chunks env).
Let rel := proj1 (proj2 (recover state)).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let closed := VEnvWF_closed wf.

Lemma path d j :
  exists X Y, decoded (domain true) = Some X /\
    decoded (wrappers j (alias d)) = Some Y /\ VIsDefEq A 1 [] X Y vprop.
Proof.
  induction j as [|j ih].
  - destruct (@typed env A [alpha] core_alpha_eq rel (@read_alpha [alpha])
      (alias d) [] [] prop eq_refl (wrapper_grade [] d 0)) as [Y [T [r [t ty]]]].
    change (Some vprop = Some T) in t. injection t as <-.
    destruct (@typed_path env tr A [alpha] formed state (length env) []
      (alias d) Y vprop I r ty) as [X [x e]].
    exists X,Y. split; [destruct d;exact x|]. exact (conj r (VDF_symm e)).
  - destruct ih as [X [Y [x [y e]]]].
    exists X,(VApp (VLam vprop (VBVar 0)) Y). split; [exact x|]. split.
    + unfold decoded in *. cbn [wrappers wrap read]. now rewrite y.
    + pose proof (VDF_beta (@VDF_bvar A 1 _ _ _ (VLookupZero vprop []))
        (VIsDefEq_refl_r e)) as b.
      cbn in b. rewrite vliftN_zero in b. exact (VDF_trans e (VDF_symm b)).
Qed.

Lemma products_path d j k :
  exists X Y v, decoded (products k (domain true)) = Some X /\
    decoded (products k (wrappers j (alias d))) = Some Y /\
    VIsDefEq A 1 [] X Y (VSort v).
Proof.
  induction k as [|k ih].
  - destruct (path d j) as [X [Y h]]. exists X,Y,VLZero. exact h.
  - destruct ih as [X [Y [v [x [y e]]]]].
    exists (VForallE vprop X),(VForallE vprop Y),(VLIMax (VLSucc VLZero) v).
    unfold decoded in *. cbn [products read].
    rewrite (@deepen [alpha] _ 0 1 X (Nat.le_0_l _) x), (@deepen [alpha] _ 0 1 Y (Nat.le_0_l _) y).
    split; [reflexivity|]. split; [reflexivity|].
    exact (VDF_forallEDF (VHasType_sort A 1 [] VLZero I) (VIsDefEq_weak0 [vprop] closed e)).
Qed.

Theorem header_path d k j :
  exists X Y v, decoded (inferred k true) = Some X /\
    decoded (header d k j true) = Some Y /\ VIsDefEq A 1 [] X Y (VSort v).
Proof.
  destruct (path d j) as [D [U [a [_ q]]]].
  destruct (products_path d j k) as [X [Y [v [x [y e]]]]].
  exists (VForallE D X),(VForallE D Y),(VLIMax VLZero v).
  unfold decoded in *. unfold header,inferred,ty. cbn [read].
  rewrite a, (@deepen [alpha] _ 0 1 X (Nat.le_0_l _) x),
    (@deepen [alpha] _ 0 1 Y (Nat.le_0_l _) y).
  split; [reflexivity|]. split; [reflexivity|].
  exact (VDF_forallEDF (VIsDefEq_refl_l q) (VIsDefEq_weak0 [D] closed e)).
Qed.

Theorem declarative d k j :
  exists x Y, decoded (term k true) = Some x /\ decoded (header d k j true) = Some Y /\
    VHasType A 1 [] x Y.
Proof.
  destruct (header_path d k j) as [X [Y [v [p [q e]]]]].
  destruct (@typed env A [alpha] core_alpha_eq rel (@read_alpha [alpha])
    (term k true) [] [] _ eq_refl (term_grade k true)) as [x [T [r [t ty]]]].
  change (decoded (inferred k true) = Some T) in t. rewrite p in t. injection t as <-.
  exists x,Y. exact (conj r (conj q (VDF_defeqDF e ty))).
Qed.

Theorem extension d k j :
  exists a E, certified (returned d k j true) (a::tr) E /\ chunks (returned d k j true).
Proof.
  destruct (declarative d k j) as [x [Y [r [t ty]]]].
  set (v := semantic BodyChecks.fresh 1 Y x).
  destruct (@entry_valid theorem A v wf ty (proj1 (all_names rel BodyChecks.fresh) eq_refl))
    as [E [step sched]].
  exists (result_decl theorem v), E. split; [|exact (constant_ok _ _ _ _ _ formed)].
  constructor.
  - exact (entry_scan theorem BodyChecks.fresh r t (parsed state)).
  - exact (VEnvDeclsWF_decl step (history state)).
  - exact (scheduled_declaration wf (safe state) step sched).
Qed.

End History.

Definition complete out :=
  exists tr E, length tr = 10 /\ certified out tr E /\ chunks out /\
    rebuild out = Some E /\ corresponds out E /\ sound E.

Theorem history_of_returned d k j : complete (returned d k j true).
Proof.
  destruct extended as [tr [A [len [state formed]]]].
  destruct (extension state formed d k j) as [a [E [cert valid]]].
  exists (a::tr),E. split; [now cbn;rewrite len|].
  exact (conj cert (conj valid (recover cert))).
Qed.

(** The same f is used for every plain input in the history. The two
    generated actions inside BodyChecks.test use their original fuel 2. *)
Definition trial d k j ok f :=
  test f ++ map (plain f) (aliases ++ [example d k j ok]).

Lemma chain_actions ds xs ys :
  process ds (xs ++ ys) = (mid <- process ds xs ;; process mid ys).
Proof.
  revert ds. induction xs as [|a xs ih]; intro ds; [reflexivity|].
  cbn [app process]. destruct (perform ds a); [apply ih|reflexivity..].
Qed.

Lemma alias_prefix f :
  check_declarations (S (S f)) ds aliases = Accept env.
Proof. reflexivity. Qed.

Theorem full_run d k j ok f :
  process [] (trial d k j ok f) = admit f env (example d k j ok).
Proof.
  unfold trial. rewrite chain_actions,all_fuels.
  destruct f as [|[|f]].
  - rewrite admission. pose proof (proj1 (thresholds d k j ok)).
    destruct (Nat.leb_spec (threshold d k j ok) 0);[lia|reflexivity].
  - rewrite short. reflexivity.
  - cbn [Syntax.bind Nat.leb]. rewrite map_app, chain_actions, public_batch, alias_prefix.
    cbn [map process perform Syntax.bind Nat.leb].
    destruct (admit (S (S f)) env (example d k j ok));reflexivity.
Qed.

Theorem checked_run d k j ok f out :
  process [] (trial d k j ok f) = Accept out ->
  ok = true /\ threshold d k j ok <= f /\ complete out.
Proof.
  rewrite full_run,accepted_iff. intros [yes [fuel ->]].
  exact (conj yes (conj fuel (history_of_returned d k j))).
Qed.

Print Assumptions path.
Print Assumptions products_path.
Print Assumptions header_path.
Print Assumptions declarative.
Print Assumptions extension.
Print Assumptions history_of_returned.
Print Assumptions chain_actions.
Print Assumptions alias_prefix.
Print Assumptions full_run.
Print Assumptions checked_run.
