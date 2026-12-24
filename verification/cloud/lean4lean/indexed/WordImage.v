(** Eventual outputs, including the exact annotations of the local
    residual. The observation forgets depth fuel but keeps the fixed
    NormalReduction round limit. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView BottomSelf PrefixMatchAlias SpineTrap SpineTrapWords.
From Joint Require BottomRawInfer ReferenceWhnfProgram Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import WordFlow.

Definition fits w := length_used w < normal_whnf_rounds.

Lemma room w f : allowed w f normal_whnf_rounds=true <->
  Nat.min 2 (length_used w)<=f /\ fits w.
Proof. unfold allowed. rewrite andb_true_iff,!Nat.leb_le. reflexivity. Qed.

Section Image.
Variables (b:Arrows.tree) (good:bool) (ps:list name) (g:context).
Let env:=table b good.

Definition returns w x y := exists n, whnf n env ps g (wrap w x)=Accept y.

Lemma full x y : program g x -> core_supported env x=true ->
  (returns [] x y <-> VRTClosure raw x y /\ forall z, ~raw y z).
Proof. intros pg ok. exact (public_result ps y pg ok). Qed.

Lemma erase_or_pass w x y : program g x -> core_supported env x=true ->
  (returns w x y <-> fits w /\
    if live w then returns [] x y else y=body (ident b)).
Proof.
  intros pg ok. destruct w as [|i w].
  - change (returns [] x y <-> fits [] /\ returns [] x y).
    assert (fits []) by (exact (Nat.lt_0_succ _)). tauto.
  - split.
    + intros [[|f] eq];[discriminate|].
      unfold env in eq. rewrite (@WordFlow.public b good ps g x pg i w f ok) in eq.
      destruct (allowed _ _ _) eqn:fired;[|discriminate]. apply room in fired as [_ enough].
      split;[assumption|]. destruct (live (i::w));[now exists f|congruence].
    + intros [enough either].
      assert (pass:forall f,2<=f -> allowed (i::w) f normal_whnf_rounds=true).
      { intros f high. apply room. split;[apply Nat.le_trans with 2;[apply Nat.le_min_l|assumption]|exact enough]. }
      destruct (live (i::w)) eqn:mode.
      * apply (proj1 (@full x y pg ok)) in either as [path norm].
        destruct (count_path path) as [n steps]. exists (S (n+2)). unfold env.
        rewrite (@WordFlow.public b good ps g x pg i w _ ok),pass,mode,
          (public_core ps _ pg ok) by lia. exact (core_complete env ps pg steps norm (le_n _)).
      * exists 3. unfold env. rewrite (@WordFlow.public b good ps g x pg i w 2 ok),pass,mode by lia.
        congruence.
Qed.

Lemma outcomes w x : program g x -> core_supported env x=true -> forall n,
  whnf n env ps g (wrap w x)=Decline OutOfFuel \/
  exists y,whnf n env ps g (wrap w x)=Accept y.
Proof.
  intros pg ok n.
  assert (local_run:forall f,whnf f env ps g x=Decline OutOfFuel \/
            exists y,whnf f env ps g x=Accept y).
  { intro f. rewrite (public_core ps _ pg ok).
    destruct (@core_sound env ps g f x pg) as [no|[y [yes _]]];[auto|right;now exists y]. }
  destruct w as [|i w];[apply local_run|]. destruct n as [|f];[left;reflexivity|].
  unfold env. rewrite (@WordFlow.public b good ps g x pg i w _ ok).
  destruct (allowed _ _ _);[|auto]. destruct (live _);[apply local_run|right;eexists;reflexivity].
Qed.
End Image.

Print Assumptions room.
Print Assumptions full.
Print Assumptions erase_or_pass.
Print Assumptions outcomes.
