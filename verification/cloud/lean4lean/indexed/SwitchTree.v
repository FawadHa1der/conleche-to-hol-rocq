(** Open arrow programs at the leaves of an arbitrary binary tree.
    A node computes its branch by forcing a transparent definition
    through Direct and dispatching the resulting dual constructor. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.
From LeanPort Require Import EagerPolicy WhnfPolicy.
From Joint Require Import ArrowMachine RunHeadMachine NestedPlan NestedLoop
  NestedActive NestedReflect MixedLoop MixedLookup MixedActive MixedReflect
  JointRest JointSafety JointRoute JointStop JointIdle.
From Joint Require Reopen.
From Joint Require Import MixedPublic JointLoop JointCore.
From Joint Require Import JointPublic BodyChecks IotaRun IotaRunTyped.
From Joint Require MixedExample.
From Joint Require Import Arrows WeakHead LabelledProgram SwitchKey.

Inductive menu : Type :=
| program_at (t : tm tree)
| pick (b:bool) (l r:menu).

Fixpoint code (p:nat -> expr) a :=
  match a with
  | program_at t => emit p t
  | pick b l r => gate b (code p l) (code p r)
  end.
Fixpoint chosen a :=
  match a with
  | program_at t => t
  | pick b l r => side b (chosen l) (chosen r)
  end.
Fixpoint height a :=
  match a with
  | program_at _ => 0
  | pick b l r => S (side b (height l) (height r))
  end.
Fixpoint well d a :=
  match a with
  | program_at t => Arrows.scoped d t
  | pick _ l r => well d l /\ well d r
  end.

Lemma scope d a : well d a -> Arrows.scoped d (chosen a).
Proof.
  induction a as [t|b l ih r jh];[tauto|]. intros [x y];destruct b;[apply ih|apply jh];assumption.
Qed.

Lemma readable ps d p q a : reads ps d p q -> well d a ->
  exists X, read ps d (code p a) = Some X.
Proof.
  intro leaf. induction a as [t|b l ih r jh];intro ok.
  - eexists. exact (emit_read leaf ok).
  - destruct (ih (proj1 ok)) as [L rl]. destruct (jh (proj2 ok)) as [R rr].
    cbn [code gate TwinStep.call read]. rewrite rl,rr. destruct b;eexists;reflexivity.
Qed.

Definition guard h f := match h with 0 => true | _ => 2*h+3 <=? f end.

Lemma step b p l r ps g f :
  core f ds ps g (gate b (code p l) (code p r)) =
  if 5 <=? f then core (f-2) ds ps g (code p (side b l r)) else Decline OutOfFuel.
Proof.
  destruct f as [|[|k]];try reflexivity. rewrite choose_core. cbn [Nat.sub]. rewrite Nat.sub_0_r.
  destruct b;reflexivity.
Qed.

Theorem cost p a ps g f :
  core f ds ps g (code p a) =
  if guard (height a) f then core (f-2*height a) ds ps g (emit p (chosen a))
  else Decline OutOfFuel.
Proof.
  revert f. induction a as [t|b l ih r jh];intro f;[cbn [code guard height chosen];now rewrite Nat.sub_0_r|].
  assert (one : forall a, (forall j, core j ds ps g (code p a) =
      if guard (height a) j then core (j-2*height a) ds ps g (emit p (chosen a)) else Decline OutOfFuel) ->
      (if 5 <=? f then core (f-2) ds ps g (code p a) else Decline OutOfFuel) =
      if guard (S (height a)) f then core (f-2*S (height a)) ds ps g (emit p (chosen a))
      else Decline OutOfFuel).
  { intros a eq. rewrite eq. replace (f-2-2*height a) with (f-2*S (height a)) by lia.
    destruct (height a) as [|n];[reflexivity|]. unfold guard.
    destruct (Nat.leb_spec 5 f),(Nat.leb_spec (2*S n+3) (f-2)),
      (Nat.leb_spec (2*S (S n)+3) f);try lia;reflexivity. }
  cbn [code height chosen]. rewrite step. destruct b;[exact (one l ih)|exact (one r jh)].
Qed.

Section Execution.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  {a:menu} (slots_ok:slots g d) (rd:reads ps d p q) (sc:well d a).

Theorem public f :
  whnf f ds ps g (code p a) =
  if guard (height a) f then whnf (f-2*height a) ds ps g (emit p (chosen a))
  else Decline OutOfFuel.
Proof.
  assert (leaf : program g (emit p (chosen a))) by (exists d,p,(chosen a);auto using scope).
  pose proof (read_supported (emit_read rd (scope sc)) ds) as ok.
  rewrite (public_core ps _ leaf ok),<-cost. destruct f as [|f];[reflexivity|].
  destruct (readable rd sc) as [X r]. unfold whnf. rewrite (read_supported r ds).
  change (whnf_loop (whnf_round_limit NormalReduction)
    (checker f ds ps) f ds ps g (code p a) = core (S f) ds ps g (code p a)).
  assert (endpt : core (S f) ds ps g (code p a) = Decline OutOfFuel \/
    exists y, core (S f) ds ps g (code p a) = Accept y /\ quiet y).
  { rewrite cost. destruct (guard _ _); [|now left].
    destruct (@core_sound ds ps g (S f - 2*height a) _ leaf) as [h|(x & h & _ & done)].
    - now left.
    - right. exists x. auto. }
  destruct endpt as [h|(x & h & done)];rewrite h;rewrite expand_core in h.
  - unfold whnf_loop. apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite h.
  - exact (first_round (quiet_finish done h)).
Qed.

Theorem output y :
  (exists f, whnf f ds ps g (code p a) = Accept y) <->
  (exists f, whnf f ds ps g (emit p (chosen a)) = Accept y).
Proof.
  split.
  - intros [f run]. rewrite public in run. destruct (guard _ _);[eauto|discriminate].
  - intros [f run]. pose proof (read_supported (emit_read rd (scope sc)) ds) as ok.
    assert (leaf : program g (emit p (chosen a))) by (exists d,p,(chosen a);auto using scope).
    destruct (proj1 (public_result ps y leaf ok) (ex_intro _ _ run)) as [r nf].
    destruct (count_path r) as [n path].
    exists (2*height a + n + 3). rewrite public.
    assert (go : guard (height a) (2*height a+n+3) = true)
      by (destruct (height a);[reflexivity|apply Nat.leb_le;lia]).
    rewrite go,(public_core ps _ leaf ok). eapply core_complete;[exact leaf|exact path|exact nf|lia].
Qed.
End Execution.

Print Assumptions scope.
Print Assumptions readable.
Print Assumptions step.
Print Assumptions cost.
Print Assumptions public.
Print Assumptions output.
