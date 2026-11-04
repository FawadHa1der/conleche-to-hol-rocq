(** Complete source equality-body depth bisimulation, through the exact
    factored body already identified with CoreDefEq.defeqBody. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction CoreCertificates CoreDefEq SourceFrame SourceScopes
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftQuick SourceShiftProofIrrelevance SourceShiftLazy SourceShiftLazyProjection SourceShiftStuck
  CachedAlternatives CachedPairNormalization CachedQuickFallback CachedEqualityTail CachedEqualityBody CachedLazyLoop.
Unset Implicit Arguments.
Module SourceShiftEqualityBody.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls CoreDefEq.
Local Opaque CoreDefEq.defeqLoopFuel.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma pair:forall cheap p d next next',p<=d ->
  (forall x y,Frame d x ->Frame d y ->next'(shift p x)(shift p y)=next x y) ->
  forall a b,Frame d a ->Frame d b ->
  CachedPairNormalization.run r env cheap(S d)next'(shift p a)(shift p b)=CachedPairNormalization.run r env cheap d next a b.
Proof.
  intros cheap p d next next' hpd hn a b ha hb;unfold CachedPairNormalization.run.
  eapply bind_same;[apply core_shift;[exact shifts|exact hpd|exact ha]|intros x hx].
  eapply bind_same;[apply core_shift;[exact shifts|exact hpd|exact hb]|intros y hy].
  apply hn;[eapply core_frames;[exact frames|exact ha|exact hx]|eapply core_frames;[exact frames|exact hb|exact hy]].
Qed.
Lemma after:forall mode p d a b x y,p<=d ->Frame d a ->Frame d b ->Frame d x ->Frame d y ->
  CachedEqualityTail.after mode r env(S d)(shift p a)(shift p b)(shift p x)(shift p y)=CachedEqualityTail.after mode r env d a b x y.
Proof.
  intros;unfold CachedEqualityTail.after;rewrite !SourceShift.equality;destruct(eqExpr x a&&eqExpr y b);
    [apply SourceShiftStuck.stuck|apply equal_shift];assumption.
Qed.
Lemma fallback:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityTail.fallback mode r env(S d)(shift p a)(shift p b)=CachedEqualityTail.fallback mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityTail.fallback;rewrite !SourceShiftReduction.projection_head.
  destruct(negb(headIsProj a)&&negb(headIsProj b));[apply SourceShiftStuck.stuck;assumption|].
  apply pair;[exact hpd|intros x y hx hy;apply after;assumption|exact ha|exact hb].
Qed.
Lemma tail:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityTail.tail mode r env(S d)(shift p a)(shift p b)=CachedEqualityTail.tail mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityTail.tail.
  rewrite(SourceShiftLazyProjection.pair env r shifts frames scopes mode p d a b hpd ha hb),(fallback mode p d a b hpd ha hb);reflexivity.
Qed.
Lemma lazy:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityBody.lazy mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.lazy mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityBody.lazy.
  eapply bind_same;[apply SourceShiftLazy.loop;[exact shifts|exact frames|exact scopes|exact hpd|exact ha|exact hb]|intros q hq].
  pose proof(SourceShiftLazy.loop_frames env r frames scopes defeqLoopFuel mode d a b q ha hb hq)as hfq.
  destruct q as[v|a' b'];cbn[SourceShiftLazy.renamed];[reflexivity|apply tail;[exact hpd|exact(proj1 hfq)|exact(proj2 hfq)]].
Qed.
Lemma normalized:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityBody.normalized mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.normalized mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityBody.normalized,CachedQuickFallback.run.
  rewrite(SourceShiftQuick.quick env r shifts frames mode p d a b hpd ha hb),(lazy mode p d a b hpd ha hb);reflexivity.
Qed.
Lemma normalize:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityBody.normalize mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.normalize mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityBody.normalize;apply pair;
    [exact hpd|intros;apply normalized;assumption|exact ha|exact hb].
Qed.
Lemma proposition:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityBody.prop mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.prop mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityBody.prop.
  rewrite(SourceShiftProofIrrelevance.proposition_irrelevance env r shifts frames p d a b hpd ha hb),(normalize mode p d a b hpd ha hb);reflexivity.
Qed.
Lemma front:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedEqualityBody.front mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.front mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CachedEqualityBody.front,CachedQuickFallback.run.
  rewrite(SourceShiftQuick.quick env r shifts frames mode p d a b hpd ha hb),(proposition mode p d a b hpd ha hb);reflexivity.
Qed.
Lemma boolean:forall mode p d a b,p<=d ->Frame d a ->
  CachedEqualityBody.boolPure mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.boolPure mode r env d a b.
Proof.
  intros mode p d a b hpd ha;unfold CachedEqualityBody.boolPure;rewrite SourceShiftReduction.bool_true,SourceShift.has_fvar.
  destruct(isBoolTrue b&&(eager mode||negb(hasFvar a)));[apply SourceShiftQuick.boolean;assumption|reflexivity].
Qed.
Theorem body:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  defeqBody mode r env(S d)(shift p a)(shift p b)=defeqBody mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;change(CachedEqualityBody.body mode r env(S d)(shift p a)(shift p b)=CachedEqualityBody.body mode r env d a b);unfold CachedEqualityBody.body;rewrite SourceShift.equality.
  destruct(eqExpr a b);[reflexivity|];rewrite(boolean mode p d a b hpd ha),(front mode p d a b hpd ha hb);reflexivity.
Qed.
End Simulation.
End SourceShiftEqualityBody.
Print Assumptions SourceShiftEqualityBody.body.
