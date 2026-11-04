(** The actual six-slot pure source knot preserves every missing
    annotated free-variable slot. Derived only from its proved structural
    frames and depth renaming; no semantic model or recursive-call
    soundness interface is assumed. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceFrame SourceScopes
  SourceShiftCalls SourceKnotShift SourceProjectionFrames CachedStoredFrames CachedIotaFrames HoleGapPreservation.
Unset Implicit Arguments.
Module SourceKnotGaps.
Import BlockInstallation CoreReduction CoreKnot SourceFrame SourceShiftCalls HoleGapPreservation.
Section Knot.
Variable env:Env.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules:CachedStoredFrames.RulesScope env.
Hypothesis rhs:CachedIotaFrames.RhsScope env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Lemma unary_gap:forall f,UnaryShift f->UnaryFrames f->forall p d e v,p<d->Gap p e->Frame d e->f d e=ret v->Gap p v.
Proof. intros f hs hf p[|d]e v hp hg he hr;[lia|exact(HoleGapPreservation.unary f hs hf p d e v ltac:(lia)hg he hr)]. Qed.
Theorem core:forall mode fuel cheap p d e v,p<d->Gap p e->Frame d e->
  whnfCore(pureKnot mode fuel)cheap env d e=ret v->Gap p v.
Proof.
  intros mode fuel cheap;eapply unary_gap.
  - exact(core_shift env _ (SourceKnotShift.renamed env scopes rules rhs projections fuel mode)cheap).
  - exact(core_frames env _ (SourceKnotShift.framed env scopes rhs projections fuel mode)cheap).
Qed.
Theorem normal:forall mode fuel p d e v,p<d->Gap p e->Frame d e->
  whnf(pureKnot mode fuel)env d e=ret v->Gap p v.
Proof.
  intros mode fuel;eapply unary_gap.
  - exact(normal_shift env _ (SourceKnotShift.renamed env scopes rules rhs projections fuel mode)).
  - exact(normal_frames env _ (SourceKnotShift.framed env scopes rhs projections fuel mode)).
Qed.
Theorem full:forall mode fuel p d e v,p<d->Gap p e->Frame d e->
  infer(pureKnot mode fuel)env d e=ret v->Gap p v.
Proof.
  intros mode fuel;eapply unary_gap.
  - exact(full_shift env _ (SourceKnotShift.renamed env scopes rules rhs projections fuel mode)).
  - exact(full_frames env _ (SourceKnotShift.framed env scopes rhs projections fuel mode)).
Qed.
Theorem io:forall mode fuel p d e v,p<d->Gap p e->Frame d e->
  inferIO(pureKnot mode fuel)env d e=ret v->Gap p v.
Proof.
  intros mode fuel;eapply unary_gap.
  - exact(io_shift env _ (SourceKnotShift.renamed env scopes rules rhs projections fuel mode)).
  - exact(io_frames env _ (SourceKnotShift.framed env scopes rhs projections fuel mode)).
Qed.
End Knot.
End SourceKnotGaps.
Print Assumptions SourceKnotGaps.normal.
Print Assumptions SourceKnotGaps.io.
