(** Depth-free memo keys are justified by the actual source knot's proved
    renaming law. A successful framed run supplies one fuel for every
    well-scoped depth, exactly as required by CSOK. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceFrame SourceScopes
  SourceShift SourceShiftCalls SourceKnotShift SourceProjectionFrames CachedStoredFrames CachedIotaFrames CachedEntry CachedInvariant.
Unset Implicit Arguments.
Module SourceKnotDepth.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls CachedEntry CachedInvariant.
Lemma frame_mono:forall d D e,d<=D ->Frame d e ->Frame D e.
Proof. intros d D e h[hw rest];split;[apply(wscoped_mono e d D h hw)|exact rest]. Qed.
Lemma unary_next:forall f,UnaryShift f ->UnaryFrames f ->forall d e,Frame d e ->f(S d)e=f d e.
Proof.
  intros f shiftf framef d e he;pose proof(shiftf d d e(Nat.le_refl d)he)as h.
  rewrite(scoped_self d e(proj1 he))in h;rewrite h.
  destruct(f d e)as[err|v]eqn:hr;[reflexivity|];cbn[mapResult ret];rewrite(scoped_self d v(proj1(framef d e v he hr)));reflexivity.
Qed.
Lemma binary_next:forall f,BinaryShift f ->forall d a b,Frame d a ->Frame d b ->f(S d)a b=f d a b.
Proof.
  intros f hf d a b ha hb;pose proof(hf d d a b(Nat.le_refl d)ha hb)as h.
  rewrite(scoped_self d a(proj1 ha)),(scoped_self d b(proj1 hb))in h;exact h.
Qed.
Lemma unary_mono:forall f,UnaryShift f ->UnaryFrames f ->forall d D e,d<=D ->Frame d e ->f D e=f d e.
Proof.
  intros f hs hf d D e h;induction h;intro he;[reflexivity|].
  rewrite(unary_next f hs hf m e(frame_mono d m e h he));apply IHh;exact he.
Qed.
Lemma binary_mono:forall f,BinaryShift f ->forall d D a b,d<=D ->Frame d a ->Frame d b ->f D a b=f d a b.
Proof.
  intros f hs d D a b h;induction h;intros ha hb;[reflexivity|].
  rewrite(binary_next f hs m a b(frame_mono d m a h ha)(frame_mono d m b h hb));apply IHh;assumption.
Qed.
Lemma unary_any:forall f,UnaryShift f ->UnaryFrames f ->forall d D e,Frame d e ->WScoped D e ->f D e=f d e.
Proof.
  intros f hs hf d D e he hw;destruct(Nat.le_ge_cases d D)as[h|h].
  - exact(unary_mono f hs hf d D e h he).
  - symmetry;apply(unary_mono f hs hf D d e h);split;[exact hw|exact(proj2 he)].
Qed.
Lemma binary_any:forall f,BinaryShift f ->forall d D a b,Frame d a ->Frame d b ->WScoped D a ->WScoped D b ->f D a b=f d a b.
Proof.
  intros f hs d D a b ha hb hwa hwb;destruct(Nat.le_ge_cases d D)as[h|h].
  - exact(binary_mono f hs d D a b h ha hb).
  - symmetry;apply(binary_mono f hs D d a b h);split;[exact hwa|exact(proj2 ha)|exact hwb|exact(proj2 hb)].
Qed.
Section Knot.
Variable env:Env.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Hypothesis rhs_scope:CachedIotaFrames.RhsScope env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Lemma unary_shift:forall field mode fuel,UnaryShift(unaryCall field(CoreKnot.pureKnot mode fuel)env).
Proof.
  intros field mode fuel;pose proof(SourceKnotShift.renamed env scopes rules_scope rhs_scope projections fuel mode)as hs.
  destruct field;cbn[unaryCall];[apply core_shift|apply core_shift|apply normal_shift|apply full_shift|apply io_shift];exact hs.
Qed.
Theorem unary_frames:forall field mode fuel,UnaryFrames(unaryCall field(CoreKnot.pureKnot mode fuel)env).
Proof.
  intros field mode fuel;pose proof(SourceKnotShift.framed env scopes rhs_scope projections fuel mode)as hf.
  destruct field;cbn[unaryCall];[apply core_frames|apply core_frames|apply normal_frames|apply full_frames|apply io_frames];exact hf.
Qed.
Theorem unary_depth:forall field mode fuel d D e,Frame d e ->WScoped D e ->
  unaryCall field(CoreKnot.pureKnot mode fuel)env D e=unaryCall field(CoreKnot.pureKnot mode fuel)env d e.
Proof. intros;apply unary_any;[apply unary_shift|apply unary_frames|assumption|assumption]. Qed.
Theorem binary_depth:forall mode fuel d D a b,Frame d a ->Frame d b ->WScoped D a ->WScoped D b ->
  CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env D a b=CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env d a b.
Proof.
  intros;apply binary_any;[apply equal_shift;apply SourceKnotShift.renamed;assumption|assumption|assumption|assumption|assumption].
Qed.
Theorem unary_backed:forall field mode fuel d e v,Frame d e ->unaryCall field(CoreKnot.pureKnot mode fuel)env d e=ret v ->UnaryBacked mode env field e v.
Proof. intros field mode fuel d e v he hr;exists fuel;intros D hw;rewrite(unary_depth field mode fuel d D e he hw);exact hr. Qed.
Theorem bool_backed:forall mode fuel d a b v,Frame d a ->Frame d b ->CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env d a b=ret v ->BoolBacked mode env(a,b)v.
Proof. intros mode fuel d a b v ha hb hr;exists fuel;intros D hwa hwb;cbn[fst snd]in *;rewrite(binary_depth mode fuel d D a b ha hb hwa hwb);exact hr. Qed.
End Knot.
End SourceKnotDepth.
Print Assumptions SourceKnotDepth.unary_backed.
Print Assumptions SourceKnotDepth.bool_backed.
