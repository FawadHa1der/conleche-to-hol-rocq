(** Combine actual generated admission, positive conversion under
    binders and the inversion of public weak-head runs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Declarations Primitives EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck FamilyStream NestedLoop NestedActive NestedReflect ReadSubBeta NestedPublic PrefixMatchAlias AutoAdmit PositiveAdmit PositiveBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition direct_only ds :=
  entries ds Direct /\ find_decl owner ds = Some (family Direct) /\ only ds.

Lemma initial : direct_only (block Direct).
Proof.
  split;[apply block_entries|]. split;[reflexivity|].
  intros n c h. change (find_decl n (recAt Direct true :: constructor_at Direct ::
    family Direct :: [])) with (find_decl n (block Direct)) in h.
  cbn [block find_decl] in h.
  destruct (name_eqb n (decl_name (recAt Direct (displayed Direct)))) eqn:e.
  - right. exact (name_eqb_eq _ _ e).
  - destruct (name_eqb n (decl_name (constructor_at Direct))),
      (name_eqb n (decl_name (family Direct)));try discriminate;
      injection h as <-;left;exact I.
Qed.

Lemma extend ds s n ps ty e : direct_only ds -> find_decl n ds = None ->
  direct_only (entry s n ps ty e::ds).
Proof.
  intros [[rec ctor] [fam others]] fresh.
  set (a := entry s n ps ty e).
  assert (name : decl_name a = n) by (destruct s;reflexivity).
  assert (same : forall m c, find_decl m ds = Some c -> find_decl m (a::ds) = Some c).
  { intros m c old. cbn [find_decl]. rewrite name.
    destruct (name_eqb m n) eqn:z;[|assumption]. apply name_eqb_eq in z. subst m. congruence. }
  split;[split;apply same;assumption|]. split;[now apply same|].
  intros m c h. cbn [find_decl] in h. destruct (name_eqb m (decl_name a)) eqn:eq.
  - injection h as <-. left. destruct s; exact I.
  - exact (others _ _ h).
Qed.

Lemma guarded b k ds s n ps ty e out :
  direct_only ds -> forecast b k ds s n ps ty e = Some out -> direct_only out.
Proof.
  intros good. unfold forecast.
  destruct (ready _ _ _ _ _ _ _ _) eqn:r;[|discriminate]. injection 1 as <-.
  apply extend;[exact good|]. unfold ready,plain_name in r.
  destruct (find_decl n ds);[discriminate|reflexivity].
Qed.

Theorem keeps b k inputs : forall ds out,
  direct_only ds -> prepare b k ds inputs = Some out -> direct_only out.
Proof.
  induction inputs as [|x xs ih];intros ds out good run;[now injection run as <-|].
  cbn [prepare] in run. destruct (one _ _ _ _) as [mid|] eqn:r;[|discriminate].
  refine (ih mid _ _ run).
  destruct x as [n ps ty []|h n ps ty e []|n ps ty e|n ps ty e []|];
    try discriminate; exact (guarded good r).
Qed.

Definition safe_runs ds E := forall ps g d e X f y,
  slots g d -> read ps d e = Some X -> whnf f ds ps g e = Accept y ->
  exists threshold Y, 0 < threshold <= f /\
    (forall j, whnf j ds ps g e = timed threshold j y) /\
    read ps d y = Some Y /\
    forall G, VWHNF E (length ps) vpat_empty G Y /\
     forall T, VCtxWF E (length ps) G -> VHasType E (length ps) G X T ->
       VIsDefEq E (length ps) G X Y T.

Theorem safe ds tr E : chunks ds -> certified ds tr E -> direct_only ds -> safe_runs ds E.
Proof.
  intros formed state [hit [fam only]] ps g d e X f y locals rd.
  assert (plain : core_structure ds owner = false).
  { unfold core_structure,core_inductive. now rewrite fam. }
  exact (@reflect_public ds ps g tr E d formed state hit plain only locals e X rd f y).
Qed.

Theorem install b k inputs ds :
  prepare b k (block Direct) inputs = Some ds ->
  attempt 2 Direct true = Accept (block Direct) /\
  check_declarations (S (S k)) (block Direct) inputs = Accept ds /\
  chunks ds /\ exists tr E, length tr = S (length inputs) /\ certified ds tr E /\
    rebuild ds = Some E /\ corresponds ds E /\ SingletonBridge.sound E /\ safe_runs ds E.
Proof.
  intro p. split;[reflexivity|].
  destruct (@admitted (single Direct) 2 [] [] venv_empty [recAt Direct true]
    (block Direct) PrefixMatchBridge.start eq_refl) as [E [old _]].
  destruct (PositiveBatch.batch (block_ok (single Direct) nil_ok) old p)
    as (run & formed & tr & A & len & final & rec & corr & sound).
  split;[assumption|]. split;[assumption|].
  exists (tr ++ [VDInduct (projected (single Direct))]),A. rewrite length_app,len.
  split;[cbn [length];lia|]. exact (conj final (conj rec (conj corr
    (conj sound (safe formed final (keeps initial p)))))).
Qed.

Print Assumptions initial.
Print Assumptions extend.
Print Assumptions guarded.
Print Assumptions keeps.
Print Assumptions safe.
Print Assumptions install.
