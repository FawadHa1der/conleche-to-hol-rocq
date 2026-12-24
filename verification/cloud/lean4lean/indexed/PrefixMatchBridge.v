(** Strengthen name-domain agreement to a reader for the entire resulting
    list. Any proposed recursor list is allowed as input. The equations
    are projected from the actual returned environment. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Injectivity Singleton SingletonStep SingletonBridge
  LimitTelescope LimitGate DualPrefix PrefixMatchReplay PrefixMatchRead PrefixMatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive form := single (s:shape) | dual.
Definition issued f :=
  match f with
  | single s => Singleton.block s
  | dual => LimitGate.block
  end.
Definition projected f :=
  match f with
  | single s => SingletonStep.output s
  | dual => LimitTelescope.decl VLZero
  end.
Definition run f fuel env recs :=
  match f with
  | single s => admit_inductive fuel env [family s] [constructor_at s] recs
  | dual => admit_inductive fuel env [indB] [ctorL;ctorR] recs
  end.

Lemma generated_scan f env tr : scan env = Some tr ->
  scan (issued f ++ env) = Some (VDInduct (projected f)::tr).
Proof.
  intro h.
  change (scan (issued f ++ env) = join (Some (VDInduct (projected f))) (Some tr)).
  rewrite <- h. destruct f as [[]|]; reflexivity.
Qed.

(** Even if the old history cannot be read, name-domain agreement
    suffices for the new block and for its exact equation update. *)
Theorem extend f fuel env tr A recs ds :
  VEnvDeclsWF tr A -> DefEqInjectivity A -> same_names env A ->
  run f fuel env recs = Accept ds ->
  exists E, ds = issued f ++ env /\
    venv_add_induct A (projected f) = Some E /\
    VEnvDeclsWF (VDInduct (projected f)::tr) E /\ sound E /\
    (forall df, venv_defeqs E df <-> In df (vid_iotas (projected f)) \/ venv_defeqs A df).
Proof.
  intros wf inj names. destruct f as [s|]; intro h.
  - destruct (SingletonBridge.bridge wf inj names h)
      as (E & ds' & _ & add & hist & _ & _ & eq & good).
    exists E. exact (conj ds' (conj add (conj hist (conj good eq)))).
  - destruct (DualPrefix.bridge wf inj names h)
      as (E & ds' & _ & add & hist & good & _).
    exists E. exact (conj ds' (conj add (conj hist (conj good
      (proj2 (DualPrefix.extend_names names add)))))).
Qed.

Record certified env tr A : Prop := {
  parsed : scan env = Some tr;
  history : VEnvDeclsWF tr A;
  safe : DefEqInjectivity A
}.

Lemma start : certified [] [] venv_empty.
Proof. constructor; [reflexivity|constructor|exact empty_injectivity]. Qed.

Theorem recover env tr A : certified env tr A ->
  rebuild env = Some A /\ corresponds env A /\ sound A.
Proof.
  intros [p h i]. destruct (from_history p h) as [r e].
  exact (conj r (conj e (sound_injective (VEnvDeclsWF_to_VEnvWF h) i))).
Qed.

Theorem admitted f fuel env tr A recs ds :
  certified env tr A -> run f fuel env recs = Accept ds ->
  exists E, certified ds (VDInduct (projected f)::tr) E /\
    venv_add_induct A (projected f) = Some E /\
    (forall df, venv_defeqs E df <-> In df (vid_iotas (projected f)) \/ venv_defeqs A df) /\
    rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  intros st h.
  pose proof (all_names (proj1 (proj2 (recover st)))) as names.
  destruct (extend (history st) (safe st) names h) as (E & eq & add & hist & ok & eqs).
  assert (next : certified ds (VDInduct (projected f)::tr) E).
  { constructor; [rewrite eq; exact (generated_scan f (parsed st))|exact hist|exact (proj1 ok)]. }
  exists E. exact (conj next (conj add (conj eqs (recover next)))).
Qed.

(** The constant signatures alone cannot recover equations. Replacing the
    left arm with the right arm leaves every signature unchanged.
    The scanner notices the different equation, and admission fails. *)
Definition wrong := recursor [alpha] (recTy LZero) (branch LZero 0) (branch LZero 0).
Definition duplicated := [wrong;ctorL;ctorR;indB].

Theorem arm_control :
  map signature duplicated = map signature LimitGate.block /\
  (exists E, rebuild duplicated = Some E /\
    (forall n, venv_constants E n = venv_constants (LimitTelescope.env VLZero) n) /\
    exists df, venv_defeqs (LimitTelescope.env VLZero) df /\ ~ venv_defeqs E df) /\
  rules duplicated <> rules LimitGate.block /\
  forall fuel, attempt fuel [wrong] = failure fuel.
Proof.
  split; [reflexivity|]. split.
  - eexists. split; [reflexivity|]. split; [intro;reflexivity|].
    exists (LimitTelescope.rule VLZero (LimitDecl.P LimitDecl.a) (LimitDecl.L LimitDecl.a) 1).
    split; [right;left;reflexivity|]. intros [x|[x|[]]]; discriminate.
  - split; [discriminate|]. intros [|[|fuel]]; reflexivity.
Qed.

Print Assumptions generated_scan.
Print Assumptions extend.
Print Assumptions start.
Print Assumptions recover.
Print Assumptions admitted.
Print Assumptions arm_control.
