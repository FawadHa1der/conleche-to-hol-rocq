(** A named seed may be spelled Bool.true. The corresponding linked
    declaration cannot simultaneously be the constructor required by
    the checker's Boolean shortcut, even in an uncertified environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld PrefixMatchAlias
  BottomView AtomCost BottomCost SpineInfer SeedGraph SeedInfer.
From Joint Require AtomProof CrossBase ReferenceInfer BottomRawInfer BottomSelfRaw
  CallEqualRaw SeedCheck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma no_probe env n s T v : present env n s T v ->
  core_is_true (const n) && core_bool_ready env=false.
Proof.
  unfold present. intro hit. cbn [core_is_true const].
  destruct (name_eqb n core_true_name) eqn:e;[|reflexivity].
  apply name_eqb_eq in e. unfold core_bool_ready.
  destruct (find_decl core_bool_name env) as [d|];[|reflexivity].
  destruct (decl_kind_of d);try reflexivity.
  unfold core_ctor_shape. rewrite <-e,hit. destruct s;now rewrite !andb_false_r.
Qed.

Definition known env g t b :=
  core_supported env t=true /\ core_is_true t && core_bool_ready env=false /\
  (BottomRawInfer.bare env 0 g t=Accept (paint b) \/
   BottomRawInfer.bare env 0 g t=Decline OutOfFuel) /\
  forall n, BottomRawInfer.bare env (S n) g t=Accept (paint b).

Lemma lift env g t a : CallEqualRaw.known env g t a -> known env g t a.
Proof. intros [sup [no rest]]. split;[assumption|]. split;[now rewrite no|assumption]. Qed.

Lemma constant env g n s T v : present env n s T v ->
  known env g (const n) T.
Proof.
  intro hit. split;[reflexivity|]. split;[exact (no_probe hit)|].
  split;[left|intro f];exact (@ReferenceInfer.lookup env n s _ v _ g false hit).
Qed.

Lemma application env g r u : installed env r ->
  known env g (raw_term (call r u)) (cod (signature r)).
Proof.
  intro ins. apply lift.
  exact (@CallEqualRaw.call env _ _ _ _ _ g _ (found_head ins) (supported env u)).
Qed.

Definition mixed x y :=
  match x,y with seed _,seed _=>False | _,_=>True end.

Lemma quick g x y : mixed x y ->
  forall rec n,core_alpha_eq (raw_term x) (raw_term y)=false ->
    core_quick rec n g (raw_term x) (raw_term y)=Accept None.
Proof.
  intros mix rec f miss. unfold core_quick. rewrite miss.
  destruct x as [t| |],y;try contradiction;try reflexivity;destruct t;reflexivity.
Qed.

Theorem raw env g f t u b c :
  known env g t b -> known env g u c ->
  (forall rec n, core_alpha_eq t u=false -> core_quick rec n g t u=Accept None) ->
  defeq f env [] g t u=CallEqualRaw.answer f t u b c.
Proof.
  intros [st [_ [lo first]]] [su [ordinary [_ second]]] quick.
  unfold CallEqualRaw.answer,CallEqualRaw.fee. destruct (core_alpha_eq t u) eqn:alpha.
  - destruct f;[reflexivity|]. unfold defeq. rewrite st,su. cbn [andb].
    rewrite CrossBase.head_step_eq. unfold defeq_step,core_quick. cbv zeta.
    now rewrite alpha.
  - cbn [orb]. apply BottomSelfRaw.raw;[assumption|assumption| | | | |].
    + intros rec n. exact (quick rec n eq_refl).
    + intro rec. unfold core_true_shortcut. destruct (core_is_true u);[|reflexivity].
      change (core_bool_ready env=false) in ordinary. now rewrite ordinary,!andb_false_r.
    + destruct lo;[right|left];assumption.
    + exact first.
    + exact second.
Qed.

(** The unchecked price may observe just the codomain of a call,
    without successful checked inference for its argument. *)
Definition visible G z a :=
  match z with
  | seed t=>typed (compatible bit) G t a
  | named _ _ T _=>T=a
  | call r _=>cod (signature r)=a
  end.

Lemma evidence env G z a k : linked env k z -> visible G z a ->
  known env (ctx G) (raw_term z) a.
Proof.
  destruct z as [t|n s T u|r u];cbn [visible];intros hit ok.
  - apply lift. now apply CallEqualRaw.local.
  - subst a. exact (@constant env (ctx G) n s T _ (proj1 hit)).
  - subst a. exact (@application env (ctx G) r u (proj1 hit)).
Qed.

Theorem unchecked env G x y a b f k j : linked env k x -> linked env j y ->
  mixed x y -> visible G x a -> visible G y b ->
  defeq f env [] (ctx G) (raw_term x) (raw_term y)=
    CallEqualRaw.answer f (raw_term x) (raw_term y) a b.
Proof.
  intros l r mix lt rt. apply raw.
  - exact (evidence l lt).
  - exact (evidence r rt).
  - exact (quick _ mix).
Qed.

Lemma observed env G z a k : linked env k z -> snd (cost z G)=returns a ->
  known env (ctx G) (raw_term z) a.
Proof.
  intros hit yes. apply (evidence hit).
  destruct z as [t|n s T u|r u].
  - apply AtomProof.of_synth. rewrite <-BottomCost.source. unfold meaning. cbn [cost] in yes. now rewrite yes.
  - cbn [cost snd] in yes. now injection yes.
  - apply SeedCheck.success in yes as [-> _]. reflexivity.
Qed.

Print Assumptions no_probe.
Print Assumptions lift.
Print Assumptions constant.
Print Assumptions application.
Print Assumptions quick.
Print Assumptions raw.
Print Assumptions evidence.
Print Assumptions unchecked.
Print Assumptions observed.
