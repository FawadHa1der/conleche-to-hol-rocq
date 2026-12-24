(** Analyze the executable two-branch recursor including neutral
    majors and surplus arguments. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck
  FamilyStream NestedLoop NestedActive NestedReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import MixedLoop LimitDecl LimitGate TwinTyped TwinStep.
From Joint Require Reopen.

Record both ds : Prop := {
  rec_present : find_decl nameF ds = Some small;
  first_present : find_decl nameL ds = Some ctorL;
  second_present : find_decl nameR ds = Some ctorR;
  ordinary : core_structure ds nameB = false
}.

Definition tag_of z :=
  match core_spine z [] with
  | (EConst n _,[]) => if name_eqb n nameL then Some true else
                       if name_eqb n nameR then Some false else None
  | _ => None
  end.

Lemma leaf_shape ds ps z b : both ds -> NestedStuck.checked ds ps z ->
  tag_of z = Some b -> exists w, z = ctor b w.
Proof.
  intros hit. unfold NestedStuck.checked,tag_of. destruct (core_spine z []) as [q xs] eqn:e.
  pose proof (Reopen.spine_rebuild e) as same. change (core_apps q xs = z) in same.
  destruct q;try discriminate. destruct xs;try discriminate. intros [c get].
  change (EConst n l = z) in same. subst z. apply get_iff in get as [f [_ [len _]]].
  destruct (name_eqb n nameL) eqn:left.
  - apply name_eqb_eq in left. subst n. rewrite (first_present hit) in f. injection f as <-.
    destruct l as [|w [|v us]];try discriminate. injection 1 as <-. now exists w.
  - destruct (name_eqb n nameR) eqn:right;[|discriminate]. apply name_eqb_eq in right.
    subst n. rewrite (second_present hit) in f. injection f as <-.
    destruct l as [|w [|v us]];try discriminate. injection 1 as <-. now exists w.
Qed.

Section Rules.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  (hit:both ds) {u:level} (ok:check_levels ps [u] = Accept tt).
Variables (M l r i t:expr) (xs:list expr).
Let e := core_apps (call u M l r i t) xs.
Definition pick z := option_map (fun b => core_apps (side b l r) xs) (tag_of z).
Definition rhs b :=
  core_apps (subst_levels [alpha] [u] (branch LZero (side b 1 0))) (M::l::r::xs).

Lemma arm k b : core (S k) ds ps g (rhs b) = core k ds ps g (core_apps (side b l r) xs).
Proof.
  unfold rhs,branch. cbn [subst_levels]. rewrite apply_batch. destruct b,xs;reflexivity.
Qed.

Lemma run k :
  core (S (S k)) ds ps g e =
  (z <- core_to_constructor (checker (S k) ds ps) (S k) ds g nameB false t ;;
   match tag_of z with Some b => core (S k) ds ps g (rhs b) | None => Accept e end).
Proof.
  unfold e. change (core_apps (call u M l r i t) xs)
    with (core_apps (EConst nameF [u]) (M::l::r::i::t::xs)).
  assert (get : get_constant ds ps nameF [u] = Accept small).
  { unfold get_constant. rewrite (rec_present hit). cbn [small recAt recursor decl_params
      decl_kind_of require length Nat.eqb bind]. now rewrite ok. }
  rewrite at_head,get. cbn [bind].
  unfold core_reduce_quotient,core_reduce_recursor.
  rewrite spine_apps,app_nil_r. cbn [core_spine]. rewrite (rec_present hit).
  cbn [small recAt recursor decl_kind_of decl_type rec_num_motives rec_num_params rec_num_minors
       rec_num_indices rec_k Nat.add nth_error core_major_induct recTy over_index appB
       core_spine fst bind].
  destruct (core_to_constructor _ _ _ _ _ _ _) as [z| |];try reflexivity.
  cbn [bind]. unfold tag_of. destruct (core_spine z []) as [h args].
  destruct h;try reflexivity. cbn [rec_rules core_find_rule rule_ctor].
  destruct (name_eqb n nameL) eqn:left.
  - apply name_eqb_eq in left. subst n. unfold core_constructor. rewrite (first_present hit).
    destruct args;reflexivity.
  - destruct (name_eqb n nameR) eqn:right;[|destruct args;reflexivity].
    apply name_eqb_eq in right. subst n. unfold core_constructor. rewrite (second_present hit).
    destruct args;reflexivity.
Qed.
End Rules.

Print Assumptions leaf_shape.
Print Assumptions arm.
Print Assumptions run.
