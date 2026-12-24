(** Public inference of the full dual recursor application. Inference
    is structural inside a call to infer_step. Each padding identity
    uses the same fuel for its argument. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase.
From Joint Require Import SyncFilter.

Definition synth f := infer f ds [] empty_context.

Lemma pad_index k c f : synth (2+f) (index k c) = Accept (eT one).
Proof.
  unfold synth. induction k as [|k ih];[destruct c;reflexivity|].
  change (2+f) with (S (S f)) in *. rewrite CrossBase.infer_step_eq in *.
  change (index (S k) c) with
    (EApp (ELam NameAnon BDefault (eT one) (EBVar 0)) (index k c)).
  cbn [infer_step]. rewrite ih. destruct k;reflexivity.
Qed.

Lemma pad_major j b f : synth (2+f) (major j b) = Accept (tag_type b).
Proof.
  unfold synth. induction j as [|j ih];[destruct b;reflexivity|].
  change (2+f) with (S (S f)) in *. rewrite CrossBase.infer_step_eq in *.
  replace (major (S j) b) with
    (EApp (ELam NameAnon BDefault (tag_type b) (EBVar 0)) (major j b))
    by (destruct b;reflexivity).
  cbn [infer_step]. rewrite ih. destruct j,b;reflexivity.
Qed.

Definition front :=
  EApp (EApp (EApp (EConst nameF [one]) select) (output true)) (output false).
Definition post i := EPi LimitGate.major BDefault (carrier i)
  (EApp (EApp select (lift 1 0 i)) (EBVar 0)).
Definition front_type := EPi ix BDefault (eT one) (post (EBVar 0)).

Lemma minors f : synth f front = timed 6 f front_type.
Proof. destruct f as [|[|[|[|[|[|f]]]]]];reflexivity. Qed.

Lemma plug_index k c x : subst 0 x (lift 1 0 (index k c)) = index k c.
Proof.
  induction k as [|k ih];[destruct c;reflexivity|].
  change (EApp (SwitchKey.lam (eT one) (EBVar 0))
    (subst 0 x (lift 1 0 (index k c))) =
    EApp (SwitchKey.lam (eT one) (EBVar 0)) (index k c)).
  now rewrite ih.
Qed.

Lemma partial k c f : synth f (EApp front (index k c)) =
   timed 6 f (post (index k c)).
Proof.
  destruct f as [|f];[reflexivity|].
  pose proof (minors (S f)) as h.
  unfold synth in *. rewrite CrossBase.infer_step_eq in *.
  cbn [infer_step]. rewrite h.
  destruct f as [|[|[|[|[|f]]]]];try reflexivity.
  pose proof (pad_index k c (4+f)) as i.
  change (synth (S (5+f)) (index k c) = Accept (eT one)) in i.
  unfold synth in i. rewrite CrossBase.infer_step_eq in i.
  change (5+f) with (S (S (S (S (S f))))) in i. rewrite i. destruct k;reflexivity.
Qed.

Definition target k c j b := EApp (EApp select (index k c)) (major j b).
Definition cost k := Nat.max 9 (5+k).
Definition verdict {A} f k c b (value:A) :=
  if cost k <=? f then if Bool.eqb c b then Accept value else Reject TypeMismatch
  else Decline OutOfFuel.

Theorem infer_call k c j b f : synth f (call k c j b) =
  verdict f k c b (target k c j b).
Proof.
  destruct f as [|f];[reflexivity|]. pose proof (partial k c (S f)) as h.
  change (synth (S f) (EApp (EApp front (index k c)) (major j b)) = verdict (S f) k c b (target k c j b)).
  unfold synth in *. rewrite CrossBase.infer_step_eq in *.
  cbn [infer_step] in h |- *. rewrite h.
  destruct f as [|[|[|[|[|f]]]]];try reflexivity.
  { unfold verdict,cost. rewrite (proj2 (Nat.leb_gt _ _) (ltac:(lia) : 5 < Nat.max 9 (5+k))). reflexivity. }
  pose proof (pad_major j b (4+f)) as i.
  change (synth (S (5+f)) (major j b) = Accept (tag_type b)) in i.
  unfold synth in i. rewrite CrossBase.infer_step_eq in i.
  change (5+f) with (S (S (S (S (S f))))) in i. rewrite i.
  cbn [timed Nat.leb Syntax.bind]. unfold post. rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold application_type_defeq.
  assert (e : EagerPolicy.is_eager_reduce_argument (major j b) = false)
    by (destruct j,b;reflexivity).
  rewrite e. pose proof (family k c b (5+f)) as fam. unfold conv in fam.
  change (5+f) with (S (S (S (S (S f))))) in fam. rewrite fam.
  unfold verdict,cost.
  destruct (Nat.leb_spec (Nat.max 8 (4+k)) (S (S (S (S (S f)))))),
    (Nat.leb_spec (Nat.max 9 (5+k)) (S (S (S (S (S (S f)))))));try lia;try reflexivity.
  destruct (Bool.eqb c b);[|reflexivity].
  change (Accept (EApp (EApp select (subst 0 (major j b) (lift 1 0 (index k c)))) (major j b)) =
          Accept (target k c j b)).
  now rewrite plug_index.
Qed.

Print Assumptions pad_index.
Print Assumptions pad_major.
Print Assumptions minors.
Print Assumptions plug_index.
Print Assumptions partial.
Print Assumptions infer_call.
