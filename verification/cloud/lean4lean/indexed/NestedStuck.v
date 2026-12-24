(** A Direct major can stay neutral. The core then returns the
    original application even if it normalized the major internally. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Reopen.
Definition checked ds ps h :=
  match fst (core_spine h []) with
  | EConst n us => exists d, get_constant ds ps n us = Accept d
  | _ => True
  end.

Definition field_at h :=
  match core_spine h [] with
  | (EConst n _,[p]) => if name_eqb n maker then Some p else None
  | _ => None
  end.

Lemma field_shape ds ps h p :
  entries ds Direct -> checked ds ps h -> field_at h = Some p -> h = major p.
Proof.
  intros hit. unfold checked,field_at. destruct (core_spine h []) as [q xs] eqn:e.
  pose proof (Reopen.spine_rebuild e) as same. change (core_apps q xs = h) in same.
  destruct q; try discriminate. destruct xs as [|x [|a rest]];try discriminate.
  destruct (name_eqb n maker) eqn:ok;[|discriminate]. apply name_eqb_eq in ok. subst n.
  intros [d get]. injection 1 as ->.
  apply get_iff in get as [f [_ [len _]]]. rewrite (proj2 hit) in f. injection f as <-.
  destruct l;[exact (eq_sym same)|discriminate].
Qed.

Section DirectCase.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  (hit:entries ds Direct) (plain:core_structure ds owner = false) {u:level} (ok:check_levels ps [u] = Accept tt).
Variables (M m i t:expr) (xs:list expr).
Let e := core_apps (redex u M m i t) xs.

Lemma demands k y : core (S (S k)) ds ps g e = Accept y ->
  exists z, whnf_method (checker (S k) ds ps) g t = Accept z.
Proof.
  unfold e. rewrite (dispatch_step hit ok).
  unfold core_reduce_recursor. rewrite spine_apps,app_nil_r.
  cbn [redex call ExecutableIota.start argument indexed core_spine]. rewrite (proj1 hit).
  cbn [recAt decl_kind_of decl_type rec_num_motives rec_num_params rec_num_minors
      rec_num_indices rec_k nindices Nat.add nth_error core_major_induct
      recTy with_index indexed argument B core_spine fst].
  unfold core_to_constructor. destruct (whnf_method _ _ _);try discriminate;eauto.
Qed.

Lemma no_rule rec k z d Z : whnf_method rec g t = Accept z ->
  read ps d z = Some Z -> field_at z = None ->
  core_reduce_recursor rec k ds g e = Accept None.
Proof.
  intros run rd miss.
  assert (keep : core_to_constructor rec k ds g owner false t = Accept z).
  { unfold core_to_constructor. rewrite run. cbn [bind].
    destruct z;try discriminate;try (rewrite plain; reflexivity).
    all: destruct (fst (core_spine _ _));try (rewrite plain;reflexivity);
      destruct (core_constructor _ _);[reflexivity|now rewrite plain]. }
  unfold e. unfold core_reduce_recursor. rewrite spine_apps,app_nil_r.
  cbn [redex call ExecutableIota.start argument indexed core_spine]. rewrite (proj1 hit).
  cbn [recAt decl_kind_of decl_type rec_num_motives rec_num_params rec_num_minors
      rec_num_indices rec_k nindices Nat.add nth_error core_major_induct
      recTy with_index indexed argument B core_spine fst].
  rewrite keep. cbn [bind]. unfold field_at in miss.
  destruct (core_spine z []) as [h args]. destruct h;try reflexivity.
  cbn [rec_rules core_find_rule rule_ctor]. destruct (name_eqb n maker) eqn:q;[|reflexivity].
  apply name_eqb_eq in q. subst n. unfold core_constructor. rewrite (proj2 hit).
  destruct args as [|a [|b rest]];[reflexivity|discriminate|reflexivity].
Qed.
End DirectCase.

Print Assumptions field_shape.
Print Assumptions demands.
Print Assumptions no_rule.
