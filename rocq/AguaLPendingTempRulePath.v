(** Reduce every reached environment slice to the worker's initial
    recursor table. Use syntax size to separate a full entry from a
    strict substatement. Adapted from AguaLPendingParamSlpPath and
    AguaLPendingTempSliceCalls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLPendingPersistentCode AguaLPendingLqPath
  AguaLPendingNameFrame AguaLPendingParamSlpSites AguaLPendingTempRuleRows
  AguaLPendingTempRuleScope AguaLPendingTempRuleSites AguaLPendingTempSliceCalls
  AguaLPendingTempListRead AguaLPendingTempSubPath AguaCheckerSourcePart043
  AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPendingPersistentCode AguaLPendingLqPath
  AguaLPendingTempRuleScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRulePath.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub run exec invoke ld64 X64Words.eqb.
Local Ltac site o fd Lookup Test Code :=
  apply String.eqb_eq in Test;subst o;rewrite Code in Lookup;
  injection Lookup as Eq;subst fd.

Lemma bodies m o fd k t vs :
  AguaLPendingTempRuleRows.Table m -> lookup P o = Some fd -> input m o vs ->
  Scope m k (body fd) (State t (localsInit vs)).
Proof.
  intros Table Lookup Args. destruct (special o) eqn:E.
  2: { apply plain. exact (AguaLPendingTempRuleScope.closed _ AguaLPendingTempRuleScope.checked _ _ Lookup E). }
  unfold special,spine,fire in E. apply orb_true_iff in E as [Chain|Start].
  2: { site o fd Lookup Start AguaLPendingTempRuleSites.rec_code. apply AguaLPendingTempRuleSites.recursor. }
  apply orb_true_iff in Chain as [Earlier|Levels].
  2: { site o fd Lookup Levels AguaLPendingParamSlpSites.levels_code. apply plain. reflexivity. }
  apply orb_true_iff in Earlier as [Iota|Family].
  2: { site o fd Lookup Family AguaLPendingParamSlpSites.family_code. apply AguaLPendingTempRuleSites.family;[exact Table|exact Args]. }
  apply orb_true_iff in Iota as [Major|Fire].
  - site o fd Lookup Major AguaLPendingParamSlpSites.major_code. apply AguaLPendingTempRuleSites.major. exact Args.
  - apply orb_true_iff in Fire as [First|Second].
    + site o fd Lookup First AguaLPendingParamSlpSites.fire_code. apply AguaLPendingTempRuleSites.first. exact Args.
    + site o fd Lookup Second AguaLPendingParamSlpSites.fire2_code. apply AguaLPendingTempRuleSites.second. exact Args.
Qed.

Definition Entry m owner c s := owner = "rec_fire_levels" ->
  (AguaLPendingTempSliceCalls.size c < AguaLPendingTempSliceCalls.size (body AguaCheckerSourceFn1397))%nat \/
  (c = body AguaCheckerSourceFn1397 /\
    (locals s 0 <> W 0 -> locals s 2 <> W 0 -> AguaLPendingTempSubPath.Env m (locals s 1) (locals s 2))).
Lemma smaller m owner c s d t :
  Entry m owner c s -> (AguaLPendingTempSliceCalls.size d < AguaLPendingTempSliceCalls.size c)%nat -> Entry m owner d t.
Proof.
  intros Start Less Who. left.
  destruct (Start Who) as [Lt|[Eq _]];[exact (Nat.lt_trans _ _ _ Less Lt)|now rewrite <- Eq].
Qed.
Lemma initial m o fd t vs : lookup P o = Some fd -> input m o vs ->
  Entry m o (body fd) (State t (localsInit vs)).
Proof.
  intros Lookup Arg Who. subst o. rewrite AguaLPendingParamSlpSites.levels_code in Lookup.
  injection Lookup as Eq. subst fd. right. exact (conj eq_refl Arg).
Qed.
Definition At m n c s := match n with O => True | Datatypes.S k => Scope m k c s end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable args:list word.
Variable m:mem.
Local Notation route := (Reach root fuel args m).
Hypothesis Good : active root = true.
Hypothesis No : spine root = false.
Hypothesis Before : AguaLPendingTempRuleRows.Table m.
Lemma path owner n c s : route owner n c s -> At m n c s /\ Entry m owner c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - pose proof (default_input m root args No) as Input. split.
    + destruct fuel as [|k];[exact I|exact (bodies _ _ _ _ _ _ Before Lookup Input)].
    + exact (initial _ _ _ _ _ Lookup Input).
  - split;[exact (proj1 (proj1 IH))|].
    refine (smaller _ _ _ _ _ _ (proj2 IH) _). cbn [AguaLPendingTempSliceCalls.size]. lia.
  - split;[exact (proj2 (proj1 IH) mid (AguaLPendingNameFrame.preserved _ _ _ _ _ _ _ _ Good Path) Prefix)|].
    refine (smaller _ _ _ _ _ _ (proj2 IH) _). cbn [AguaLPendingTempSliceCalls.size]. lia.
  - split.
    + destruct value;[exact (proj1 (proj1 IH))|exact (proj2 (proj1 IH))].
    + refine (smaller _ _ _ _ _ _ (proj2 IH) _). destruct value;cbn [AguaLPendingTempSliceCalls.size];lia.
  - split;[exact (proj1 IH k s)|].
    refine (smaller _ _ _ _ _ _ (proj2 IH) _). cbn [AguaLPendingTempSliceCalls.size]. lia.
  - split;[destruct k;[exact I|exact (proj1 IH)]|].
    intro Who. destruct (proj2 IH Who) as [Lt|[Eq _]];[left;exact Lt|discriminate Eq].
  - pose proof (proj1 IH vs Args (AguaLPendingNameFrame.preserved _ _ _ _ _ _ _ _ Good Path)) as Input. split.
    + destruct k;[exact I|exact (bodies _ _ _ _ _ _ Before Lookup Input)].
    + exact (initial _ _ _ _ _ Lookup Input).
Qed.
Theorem environment k s :
  route "rec_fire_levels" (Datatypes.S k) (body AguaCheckerSourceFn1397) s ->
  AguaLPendingTempSliceCalls.Environment s.
Proof.
  intros Path Live Many j n Index Read.
  destruct (proj2 (path _ _ _ _ Path) eq_refl) as [Lt|[_ Vector]].
  - exact (False_rect _ (Nat.lt_irrefl _ Lt)).
  - rewrite (AguaLPendingNameFrame.load _ _ 136 _ (AguaLPendingNameFrame.preserved _ _ _ _ _ _ _ _ Good Path) (or_introl eq_refl)) in Read.
    exact (Vector Live Many _ _ Index Read).
Qed.

Definition Reads :=
  (forall k s, route "sl_memo" (Datatypes.S k) (body AguaCheckerSourceFn1515) s ->
    AguaLPendingTempSubPath.Replacement s) /\
  (forall k s, route "sls_memo" (Datatypes.S k) (body AguaCheckerSourceFn1525) s ->
    AguaLPendingTempListRead.Lists (heap s) /\ AguaLPendingTempSubPath.Replacement s) /\
  (forall k s, route "rec_fire_levels" (Datatypes.S k) (body AguaCheckerSourceFn1397) s ->
    AguaLPendingTempListRead.Lists (heap s)).
Theorem reads : Reads -> AguaLPendingTempSliceCalls.Reads root fuel args m.
Proof.
  intros (X & Y & Z). split;[exact X|]. split;[exact Y|].
  intros k s Path. exact (conj (Z _ _ Path) (environment _ _ Path)).
Qed.
End Root.
End AguaLPendingTempRulePath.
Print Assumptions AguaLPendingTempRulePath.reads.
