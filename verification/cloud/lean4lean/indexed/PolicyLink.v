(** A frame records both the signature used for checking and the
    concrete form needed to predict reduction. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

Record frame := bind_head {
  sig : edge;
  kind : style;
  replacement : option (tm Arrows.tree)
}.
Definition code a :=
  match replacement a with
  | None=>ident (dom (sig a))
  | Some t=>Arrows.lam (dom (sig a)) t
  end.
Definition ready a :=
  match replacement a with None=>True | Some t=>Arrows.scoped 0 t end.
Definition name_of a := key (sig a).
Definition header a := paint (arr (dom (sig a)) (cod (sig a))).
Definition stored a := entry (kind a) (name_of a) [] (header a) (body (code a)).
Definition known env a := find_decl (name_of a) env=Some (stored a) /\ ready a.
Definition opens a := ReferenceWhnf.opens (kind a).

Fixpoint wrap (w:list frame) x :=
  match w with
  | []=>x
  | a::u=>EApp (EConst (name_of a) []) (wrap u x)
  end.
Definition red a w x := EApp (body (code a)) (wrap w x).

Lemma signatures env w : Forall (known env) w ->
  Forall (found env) (map sig w).
Proof.
  induction 1 as [|a w [hit _] _ ih];constructor;[|assumption].
  exists (kind a),(body (code a)). exact hit.
Qed.

Lemma same w t : term (map sig w) t=wrap w (body t).
Proof. induction w;[reflexivity|]. cbn [map term wrap]. now rewrite IHw. Qed.

Lemma supported env w x : core_supported env x=true -> core_supported env (wrap w x)=true.
Proof. induction w;[auto|]. intro ok. exact (IHw ok). Qed.

Lemma hook a w g x : program g x ->
  core_reduce_native (wrap (a::w) x)=Accept None.
Proof. intros (k & p & t & _ & _ & ->). destruct w,t;reflexivity. Qed.

Definition next a w x :=
  if opens a then WhnfContinue (red a w x) else WhnfDone (wrap (a::w) x).

Lemma first mode env ps g a w x f : known env a -> program g x ->
  go mode env ps g (S f) (wrap (a::w) x)=Accept (next a w x).
Proof.
  intros [hit _] pg. exact (@PolicyHead.call env (name_of a) (kind a) (header a)
    (body (code a)) hit mode f ps g (wrap w x) (@hook a w g x pg)).
Qed.

Lemma pass mode env ps g z a w x f : known env a -> program g x ->
  go mode env ps g (S (S f)) (EApp (body (ident z)) (wrap (a::w) x))=Accept (next a w x).
Proof.
  intros [hit ok] pg.
  pose proof (@first mode env ps g a w x (S f) (conj hit ok) pg) as one.
  unfold PolicyLocal.step,whnf_round_step in one |- *.
  change (whnf_core_step _ _ _ _ _ _ (EApp (body (ident z)) (wrap (a::w) x))) with
    (whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g (wrap (a::w) x)).
  cbn [wrap] in one |- *.
  rewrite (@PolicyHead.rebuilt env _ (kind a) (header a) (body (code a)) hit mode f ps false g _).
  rewrite (@PolicyHead.rebuilt env _ (kind a) (header a) (body (code a)) hit mode (S f) ps false g _) in one.
  exact one.
Qed.

Print Assumptions signatures.
Print Assumptions same.
Print Assumptions supported.
Print Assumptions hook.
Print Assumptions first.
Print Assumptions pass.
