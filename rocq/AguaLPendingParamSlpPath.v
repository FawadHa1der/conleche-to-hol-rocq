(** No slp_go input premise is needed beyond the worker's initial
    occupied environment headers. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLPendingPersistentCode AguaLPendingLqPath
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingParamVectors
  AguaLPendingParamSlpScope AguaLPendingParamSlpSites AguaLPendingKeyScope
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPendingPersistentCode AguaLPendingLqPath
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingParamSlpScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamSlpPath.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingParamVectors.
Module S := AguaLPendingParamSlpSites.
Module A := AguaLPendingParamSlpScope.
Module N := AguaLPendingNameFrame.
Local Opaque AguaCheckerSourceProgram W U add sub run exec invoke ld64 X64Words.eqb.

Local Ltac site o fd Lookup Test Code :=
  apply String.eqb_eq in Test;subst o;rewrite Code in Lookup;
  injection Lookup as H;subst fd.

Lemma bodies m o fd k t vs :
  D.Table m -> lookup P o = Some fd -> input m o vs ->
  Scope m o k (body fd) (State t (localsInit vs)).
Proof.
  intros Table Lookup Args. destruct (special o) eqn:E.
  2: { apply plain. exact (A.closed _ A.checked _ _ Lookup E). }
  unfold special,spine,fire in E. apply orb_true_iff in E as [Chain|Major].
  2: { site o fd Lookup Major S.major_code. apply S.from_env. }
  apply orb_true_iff in Chain as [Recursor|Slp].
  2: { site o fd Lookup Slp S.slp_code. apply S.slp. exact Args. }
  apply orb_true_iff in Recursor as [Iota|Levels].
  2: { site o fd Lookup Levels S.levels_code. apply S.levels. exact Args. }
  apply orb_true_iff in Iota as [Fire|Family].
  2: { site o fd Lookup Family S.family_code. apply S.family;[exact Table|exact Args]. }
  apply orb_true_iff in Fire as [First|Second].
  - site o fd Lookup First S.fire_code. apply S.first. exact Args.
  - site o fd Lookup Second S.fire2_code. apply S.second. exact Args.
Qed.
Definition AtFuel m o n c s := match n with O => True | Datatypes.S k => Scope m o k c s end.
Lemma path root fuel args m owner n c s :
  active root = true -> spine root = false -> D.Table m ->
  Reach root fuel args m owner n c s -> AtFuel m owner n c s.
Proof.
  intros Good No Before Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|].
    exact (bodies m root fd k m args Before Lookup (default_input m root args No)).
  - exact (proj1 IH).
  - exact (proj2 IH mid (N.preserved _ _ _ _ _ _ _ _ Good Path) Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|]. exact (bodies _ _ _ _ _ _ Before Lookup
      (proj1 (IH vs Args (N.preserved _ _ _ _ _ _ _ _ Good Path)))).
Qed.
Theorem names root fuel args m :
  active root = true -> spine root = false -> D.Table m ->
  AguaLPendingKeyScope.Params root fuel args m "slp_go".
Proof.
  intros Good No Before k s outputs es n Path Args.
  pose proof (N.preserved _ _ _ _ _ _ _ _ Good Path) as Keep.
  pose proof (path _ _ _ _ _ _ _ _ Good No Before Path) as Here.
  exact (N.readable _ _ _ Keep (proj2 (Here [n] Args Keep) eq_refl)).
Qed.
End AguaLPendingParamSlpPath.
Print Assumptions AguaLPendingParamSlpPath.names.
