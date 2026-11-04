(** Depth-renaming for exact dependent-domain opening and the bounded
    lambda-comparison loop, including its full body/type certificate. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction CoreDefEq SourceFrame SourceShift SourceShiftCalls
  SourceShiftInferenceGuards CachedOpenedComparison CachedLambdaEquality.
Unset Implicit Arguments.
Module SourceShiftLambda.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Lemma prefix:forall p d A1 B1 A2 B2(next next':Expr->Expr->Result bool),p<=d ->
  Frame d(ELam A1 B1) ->Frame d(ELam A2 B2) ->
  (forall b1 b2,Frame(S d)b1 ->Frame(S d)b2 ->next'(shift p b1)(shift p b2)=next b1 b2) ->
  CachedOpenedComparison.prefix r env(S d)next'(shift p A1)(shift p B1)(shift p A2)(shift p B2)=
  CachedOpenedComparison.prefix r env d next A1 B1 A2 B2.
Proof.
  intros p d A1 B1 A2 B2 next next' hpd h1 h2 hn.
  destruct(CachedOpenedComparison.frames d A1 B1 A2 B2 h1 h2)as[hA1[hA2[hB1 hB2]]].
  unfold CachedOpenedComparison.prefix;rewrite(equal_shift env r shifts p d A1 A2 hpd hA1 hA2).
  apply bind_equal;intros ok hok;destruct ok;[|reflexivity].
  rewrite <-(SourceShiftInferenceGuards.opening p d B1 A2 hpd),<-(SourceShiftInferenceGuards.opening p d B2 A2 hpd).
  apply hn;assumption.
Qed.
Theorem inner:forall mode p d b1 b2,p<=d ->Frame(S d)b1 ->Frame(S d)b2 ->
  CoreDefEq.defeqLamsInner mode r env(S d)(shift p b1)(shift p b2)=CoreDefEq.defeqLamsInner mode r env d b1 b2.
Proof.
  intros mode p d b1 b2 hpd h1 h2;unfold CoreDefEq.defeqLamsInner.
  rewrite(equal_shift env r shifts p(S d)b1 b2 ltac:(lia)h1 h2);apply bind_equal;intros ok hok;destruct ok;[|reflexivity].
  destruct(verifiedChecks mode);[|reflexivity].
  eapply bind_same;[apply full_shift;[exact shifts|lia|exact h1]|intros t1 ht1].
  eapply bind_same;[apply full_shift;[exact shifts|lia|exact h2]|intros t2 ht2].
  apply equal_shift;[exact shifts|lia|exact(full_frames env r frames(S d)b1 t1 h1 ht1)|exact(full_frames env r frames(S d)b2 t2 h2 ht2)].
Qed.
Theorem lambdas:forall budget mode p d A1 B1 A2 B2,p<=d ->Frame d(ELam A1 B1) ->Frame d(ELam A2 B2) ->
  CoreDefEq.defeqLams mode r env budget(S d)(shift p A1)(shift p B1)(shift p A2)(shift p B2)=
  CoreDefEq.defeqLams mode r env budget d A1 B1 A2 B2.
Proof.
  induction budget as[|budget ih];intros mode p d A1 B1 A2 B2 hpd h1 h2;rewrite !CachedLambdaEquality.pure_prefix;
    apply prefix;try assumption.
  - intros b1 b2 hb1 hb2;apply inner;assumption.
  - intros a b ha hb;pose proof(inner mode p d a b hpd ha hb)as hinner.
    destruct a;destruct b;cbn[shift]in *;try exact hinner.
    all:try solve[repeat match goal with |- context[if ?c then _ else _]=>destruct c end;exact hinner].
    pose proof(SourceShift.equality p(ELam a1 a2)(ELam b1 b2))as heq;cbn[shift]in heq;rewrite heq.
    destruct(eqExpr(ELam a1 a2)(ELam b1 b2));[reflexivity|apply ih;[lia|exact ha|exact hb]].
Qed.
End Simulation.
End SourceShiftLambda.
Print Assumptions SourceShiftLambda.lambdas.
