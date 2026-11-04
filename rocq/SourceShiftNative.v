(** Exact native-Nat reduction is stable under source depth renaming,
    including short-circuiting of the second argument and unsupported errors. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreNative CoreReduction SourceFrame SourceReduction SourceNative
  SourceShift SourceShiftCalls SourceShiftReduction CachedNative.
Unset Implicit Arguments.
Module SourceShiftNative.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls.
Lemma result_fixed:forall c a b p,option_map(shift p)(CoreNative.natOpResult c a b)=CoreNative.natOpResult c a b.
Proof.
  intros;destruct(CoreNative.natOpResult c a b)as[e|]eqn:hr;[|reflexivity];cbn[option_map].
  rewrite SourceShift.closed_self;[reflexivity|exact(proj1(SourceNative.result_closed c a b e hr))].
Qed.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Lemma unary:forall p d a,p<=d ->Frame d a ->
  CachedNative.pureUnary(CoreReduction.checkerOps r)env(S d)(shift p a)=
  mapResult(option_map(shift p))(CachedNative.pureUnary(CoreReduction.checkerOps r)env d a).
Proof.
  intros p d a hpd ha;unfold CachedNative.pureUnary;cbn[CoreReduction.checkerOps opWhnf].
  eapply bind_map;[apply normal_shift;[exact shifts|exact hpd|exact ha]|intros w hw].
  rewrite SourceShiftReduction.raw_nat;destruct(rawNatLit w);reflexivity.
Qed.
Lemma binary:forall p d a b finish,p<=d ->Frame d a ->Frame d b ->
  (forall n m,finish n m=mapResult(option_map(shift p))(finish n m)) ->
  CachedNative.pureBinary(CoreReduction.checkerOps r)env(S d)finish(shift p a)(shift p b)=
  mapResult(option_map(shift p))(CachedNative.pureBinary(CoreReduction.checkerOps r)env d finish a b).
Proof.
  intros p d a b finish hpd ha hb hf;unfold CachedNative.pureBinary;cbn[CoreReduction.checkerOps opWhnf].
  eapply bind_map;[apply normal_shift;[exact shifts|exact hpd|exact ha]|intros wa hwa].
  rewrite SourceShiftReduction.raw_nat;destruct(rawNatLit wa)as[na|];[|reflexivity].
  eapply bind_map;[apply normal_shift;[exact shifts|exact hpd|exact hb]|intros wb hwb].
  rewrite SourceShiftReduction.raw_nat;destruct(rawNatLit wb)as[nb|];[apply hf|reflexivity].
Qed.
Theorem native:forall p d e,p<=d ->Frame d e ->
  CoreNative.reduceNat(CoreReduction.checkerOps r)env(S d)(shift p e)=
  mapResult(option_map(shift p))(CoreNative.reduceNat(CoreReduction.checkerOps r)env d e).
Proof.
  intros p d e hpd he;destruct e;cbn[shift CoreNative.reduceNat];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - apply SourceReduction.frame_app in he as[hf ha].
    destruct e1;cbn[shift CoreNative.reduceNat];try reflexivity.
    + destruct(p<=?n);reflexivity.
    + destruct l;[|reflexivity];destruct(Name_eqb n natSuccName&&natLitSupported env);[apply unary;assumption|reflexivity].
    + apply SourceReduction.frame_app in hf as[hhead hb].
      destruct e1_1;cbn[shift CoreNative.reduceNat];try reflexivity.
      * destruct(p<=?n);reflexivity.
      * destruct l;[|reflexivity].
        destruct(Name_mem n CoreNative.binaryNames&&CoreNative.natOpStored env n).
        -- apply binary;try assumption;intros x y;cbn[mapResult ret];rewrite result_fixed;reflexivity.
        -- destruct(Name_mem n CoreNative.natOpWfNames&&natLitSupported env);[apply binary;try assumption;reflexivity|reflexivity].
Qed.
End Simulation.
End SourceShiftNative.
Print Assumptions SourceShiftNative.native.
