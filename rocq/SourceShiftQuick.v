(** Quick equality, offset arithmetic and projection-head normalization
    commute with depth renaming, retaining both successful Boolean answers
    and the original normalized error results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction CoreDefEq SourceFrame SourceReduction
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftInferenceGuards SourceShiftLambda CachedOpenedComparison CachedEqualityBasics.
Unset Implicit Arguments.
Module SourceShiftQuick.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls.
Local Opaque CoreDefEq.lamsFuel.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Theorem quick:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreDefEq.quickDefEq mode r env(S d)(shift p a)(shift p b)=CoreDefEq.quickDefEq mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;unfold CoreDefEq.quickDefEq;rewrite SourceShift.equality;destruct(eqExpr a b);[reflexivity|].
  destruct a;destruct b;cbn[shift];try reflexivity.
  all:try solve[repeat match goal with |- context[if ?c then _ else _]=>destruct c end;reflexivity].
  - rewrite(SourceShiftLambda.lambdas env r shifts frames CoreDefEq.lamsFuel mode p d a1 a2 b1 b2 hpd ha hb);reflexivity.
  - assert(hla:Frame d(ELam a1 a2))by(apply SourceReduction.frame_lam;apply SourceReduction.frame_pi;exact ha).
    assert(hlb:Frame d(ELam b1 b2))by(apply SourceReduction.frame_lam;apply SourceReduction.frame_pi;exact hb).
    destruct(CachedOpenedComparison.frames d a1 a2 b1 b2 hla hlb)as[hA[hB[hopenA hopenB]]].
    rewrite(equal_shift env r shifts p d a1 b1 hpd hA hB);apply bind_equal;intros ok hok;destruct ok;[|reflexivity].
    rewrite <-(SourceShiftInferenceGuards.opening p d a2 b1 hpd),<-(SourceShiftInferenceGuards.opening p d b2 b1 hpd).
    rewrite(equal_shift env r shifts p(S d)_ _ ltac:(lia)hopenA hopenB);reflexivity.
Qed.
Theorem boolean:forall p d a,p<=d ->Frame d a ->
  CoreDefEq.boolTrueShortcut r env(S d)(shift p a)=CoreDefEq.boolTrueShortcut r env d a.
Proof.
  intros;unfold CoreDefEq.boolTrueShortcut;eapply bind_same;[apply normal_shift;[exact shifts|exact H|exact H0]|intros w hw].
  rewrite SourceShiftReduction.bool_true;reflexivity.
Qed.
Theorem offset:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreDefEq.defeqOffset r env(S d)(shift p a)(shift p b)=CoreDefEq.defeqOffset r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CoreDefEq.defeqOffset;rewrite !SourceShiftReduction.zero,!SourceShiftReduction.literal,!SourceShiftReduction.predecessor.
  destruct(CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b);[reflexivity|].
  destruct(CoreDefEq.isLit a&&CoreDefEq.isLit b);[reflexivity|].
  destruct(CoreDefEq.natPred a)as[x|]eqn:hx;[|reflexivity];destruct(CoreDefEq.natPred b)as[y|]eqn:hy;[|reflexivity].
  cbn[option_map];rewrite(equal_shift env r shifts p d x y hpd
    (CachedEqualityBasics.predecessor_frame d a x ha hx)(CachedEqualityBasics.predecessor_frame d b y hb hy));reflexivity.
Qed.
Theorem projection:forall p d e,p<=d ->Frame d e ->
  CoreDefEq.tryUnfoldProjApp r env(S d)(shift p e)=mapResult(option_map(shift p))(CoreDefEq.tryUnfoldProjApp r env d e).
Proof.
  intros p d e hpd he;unfold CoreDefEq.tryUnfoldProjApp;rewrite SourceShiftReduction.projection_head;destruct(CoreDefEq.headIsProj e);[|reflexivity].
  eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact he]|intros w hw].
  rewrite SourceShift.equality;destruct(eqExpr w e);reflexivity.
Qed.
Definition delta p q:=match q with CoreDefEq.Cont a b=>CoreDefEq.Cont(shift p a)(shift p b)|_=>q end.
Theorem delta_quick:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreDefEq.deltaQuick mode r env(S d)(shift p a)(shift p b)=mapResult(delta p)(CoreDefEq.deltaQuick mode r env d a b).
Proof.
  intros mode p d a b hpd ha hb;unfold CoreDefEq.deltaQuick;rewrite(quick mode p d a b hpd ha hb).
  destruct(CoreDefEq.quickDefEq mode r env d a b)as[err|q];[reflexivity|destruct q as[[]|];reflexivity].
Qed.
End Simulation.
End SourceShiftQuick.
Print Assumptions SourceShiftQuick.quick.
Print Assumptions SourceShiftQuick.delta_quick.
