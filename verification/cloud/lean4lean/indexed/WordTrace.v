(** Exact correspondence on open arrow trees. Only the local program
    needs a scope proof, an assumption telescope and readable labels. *)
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

From Joint Require Import WordImage.

Section Trace.
Variables (b:Arrows.tree) (good:bool) (ps:list name) (g:context)
  (k:nat) (p:nat->expr) (q:nat->VExpr) (t:tm Arrows.tree).
Hypotheses (sg:slots g k) (sc:Arrows.scoped k t) (rd:reads ps k p q).
Let env:=table b good.
Let seed:=emit p t.
Let pg:program g seed := ex_intro _ k (ex_intro _ p (ex_intro _ t (conj sg (conj sc eq_refl)))).
Let ok:=read_supported (emit_read rd sc) env.

Theorem image w y :
  returns b good ps g w seed y <->
  fits w /\ if live w then
    exists u, VRTClosure labelled_wh t u /\ y=emit p u /\ forall v,~wh_step (forget u) v
  else y=body (ident b).
Proof.
  rewrite (@erase_or_pass b good ps g w seed y pg ok).
  destruct (live w);[|tauto]. rewrite <- (result_image env y sg sc rd). reflexivity.
Qed.

Theorem halts w :
  (exists f y,whnf f env ps g (wrap w seed)=Accept y) <->
  fits w /\ (live w=false \/ wh_halts (forget t)).
Proof.
  rewrite <-(@ArrowMachine.halting env ps g k p q t sg sc rd).
  assert (order: (exists f y,whnf f env ps g (wrap w seed)=Accept y) <->
    exists y,returns b good ps g w seed y).
  { split;[intros [f [y hit]];now exists y,f|intros [y [f hit]];now exists f,y]. }
  rewrite order. split.
  - intros [y got]. apply (@erase_or_pass b good ps g w seed y pg ok) in got as [room hit].
    split;[exact room|]. destruct (live w);[|auto]. destruct hit as [f yes]. right. now exists f,y.
  - intros [room yes]. destruct (live w) eqn:flag.
    + destruct yes as [bad|[f [y got]]];[discriminate|]. exists y.
      rewrite (@erase_or_pass b good ps g w seed y pg ok),flag. split;[assumption|now exists f].
    + exists (body (ident b)). rewrite (@erase_or_pass b good ps g w seed _ pg ok),flag. auto.
Qed.

Theorem exhausted w :
  (forall f,whnf f env ps g (wrap w seed)=Decline OutOfFuel) <->
    ~fits w \/ (live w=true /\ ~wh_halts (forget t)).
Proof.
  assert (no: (forall f,whnf f env ps g (wrap w seed)=Decline OutOfFuel) <->
    ~(exists f y,whnf f env ps g (wrap w seed)=Accept y)).
  { split.
    - intros all [f [y yes]]. specialize (all f). congruence.
    - intros none f. destruct (@outcomes b good ps g w seed pg ok f) as [miss|[y hit]];
        [exact miss|exfalso;apply none;now exists f,y]. }
  rewrite no,halts. destruct (live w), (lt_dec (length_used w) normal_whnf_rounds);
    unfold fits;intuition discriminate.
Qed.

Theorem budget w n y : fits w -> live w=true ->
  ticks n (forget t) y -> (forall z,~wh_step y z) ->
  exists u,y=forget u /\ forall f,n+2<=f ->
    whnf (S f) env ps g (wrap w seed)=Accept (emit p u).
Proof.
  intros room_ mode path norm.
  destruct (@ArrowMachine.budget env ps g k p q t n y sg sc rd path norm) as [u [eq later]].
  exists u. split;[assumption|]. intros f le. destruct w as [|i w];[apply later;lia|].
  assert (enough:allowed (i::w) f normal_whnf_rounds=true).
  { apply room. split;[apply Nat.le_trans with 2;[apply Nat.le_min_l|lia]|assumption]. }
  unfold env. rewrite (@WordFlow.public b good ps g seed pg i w f ok),enough,mode. now apply later.
Qed.
End Trace.

Print Assumptions image.
Print Assumptions halts.
Print Assumptions exhausted.
Print Assumptions budget.
