(** The reverse fold in infer_pis_leaf. Only successful loads from the
    as yet unread prefix of array 145 need a denotation. A successful
    imax extends the level graph and leaves this array unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSchemas AguaLArenaExtraConstructorFrame AguaLPendingPinPushes
  AguaLPendingPinReadLevel AguaLPendingWorkerInternerFrame AguaLPendingWorkerGraphEffects
  AguaLPendingRomTrees AguaLPendingWorkerLevelSites AguaLPendingWorkerLeafEffects
  AguaLPendingChildRead AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSchemas AguaLArenaExtraConstructorFrame AguaLPendingRomTrees
  AguaLPendingWorkerGraphEffects AguaLPendingChildRead.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildFold.
Local Notation P := AguaCheckerSourceProgram.
Lemma zero : U (W 0) = 0. Proof. reflexivity. Qed.
Lemma one : U (W 1) = 1. Proof. reflexivity. Qed.
Lemma same_array m t j x :
  words t (tier0 145) = words m (tier0 145) ->
  ld64 t (tier0 145) j = Ok x -> ld64 m (tier0 145) j = Ok x.
Proof. intro Arr. unfold ld64. rewrite Arr. trivial. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub ld64 run exec invoke X64Words.eqb.

Definition Domain (s:state) := forall i x,
  U i < U (locals s 4) ->
  ld64 (heap s) (tier0 145) (add (locals s 6) i) = Ok x ->
  Readable (heap s) x.
Definition Guard := Compare Ne (Var 10) (Const (W 0)).
Definition Dec := Assign 10 (Binary BSub (Var 10) (Const (W 1))).
Definition Args := [Ld64 145 (Binary BAdd (Var 6) (Var 10)); Var 9].
Definition Body := Seq Dec (Call [9%nat] "intern_imax" Args).
Definition index s := sub (locals s 10) (W 1).
Definition Invariant s := exists g,
  Ready g (heap s) /\ Has g (locals s 9) /\
  forall i x, U i < U (locals s 10) ->
    ld64 (heap s) (tier0 145) (add (locals s 6) i) = Ok x -> Has g x.
Lemma start s : Good (heap s) -> Readable (heap s) (locals s 9) ->
  Domain s -> Invariant (setLoc s 10 (locals s 4)).
Proof.
  intros Before Acc Fields. destruct (ready _ Before) as [g Built].
  exists g. split;[exact Built|]. split;[exact (tree _ _ _ Built Acc)|].
  intros i x Small Load. exact (tree _ _ _ Built (Fields i x Small Load)).
Qed.

Lemma decrease s : evalC Guard s = Ok true -> U (index s) < U (locals s 10).
Proof.
  cbn [Guard evalC evalCmp evalE bind]. intro Test. injection Test as Nonzero.
  apply negb_true_iff in Nonzero. apply X64Words.eqb_false in Nonzero.
  assert (Positive : U (locals s 10) <> 0).
  { intro Same. apply Nonzero. apply U_injective. rewrite zero. exact Same. }
  pose proof (U_range (locals s 10)).
  unfold index. rewrite sub_unsigned,one.
  rewrite Z.mod_small;lia.
Qed.
Lemma prefix k s t : step P (exec P k) Dec s = Ok (Normal,t) ->
  t = setLoc s 10 (index s).
Proof. intro Run. change (Ok (Normal,setLoc s 10 (index s)) = Ok (Normal,t)) in Run.
  injection Run as Same. symmetry. exact Same. Qed.
Lemma read s values :
  evalArgs Args (setLoc s 10 (index s)) = Ok values ->
  exists x, ld64 (heap s) (tier0 145) (add (locals s 6) (index s)) = Ok x /\
    values = [x;locals s 9].
Proof.
  intro Eval.
  change (bind (ld64 (heap s) (tier0 145) (add (locals s 6) (index s)))
    (fun x => Ok [x;locals s 9]) = Ok values) in Eval.
  destruct (bind_ok Eval) as (x & Load & End). exists x. split;[exact Load|].
  injection End as Eq. symmetry. exact Eq.
Qed.
Lemma values k s u vs : Invariant s -> evalC Guard s = Ok true ->
  step P (exec P k) Dec s = Ok (Normal,u) ->
  evalArgs Args u = Ok vs ->
  forall x, In x vs -> AguaLPendingWorkerLeafEffects.Present (heap u) x.
Proof.
  intros (g & Built & Acc & Fields) Guarded DecStep Eval.
  pose proof (prefix _ _ _ DecStep) as Mid. subst u.
  destruct (read _ _ Eval) as (x & Load & Eq). subst vs.
  intros h [Eq|[Eq|[]]]; subst h.
  - exact (AguaLPendingWorkerLevelSites.physical _ _ _ Built (Fields _ _ (decrease _ Guarded) Load)).
  - exact (AguaLPendingWorkerLevelSites.physical _ _ _ Built Acc).
Qed.

Lemma next k s t : Invariant s -> evalC Guard s = Ok true ->
  step P (exec P k) Body s = Ok (Normal,t) -> Invariant t.
Proof.
  intros (g & Built & Acc & Fields) Guarded Run.
  change (step P (exec P k) (Call [9%nat] "intern_imax" Args)
    (setLoc s 10 (index s)) = Ok (Normal,t)) in Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & u & Eval & Call & Last).
  destruct (read _ _ Eval) as (x & Load & Eq). subst xs.
  pose proof (decrease _ Guarded) as Small.
  destruct (imax_value g k (setLoc s 10 (index s)) x (locals s 9) vs u Built
    (Fields _ _ Small Load) Acc Call) as (Back & h & Reply & after & New & More & Found).
  pose proof (AguaLPendingWorkerInternerFrame.frame CIMax k _ _ _ _ eq_refl Call) as F.
  assert (Arr : words (heap u) (tier0 145) = words (heap s) (tier0 145)).
  { apply (extra_arrays _ _ _ _ F);discriminate. }
  subst vs t. exists after. split;[exact New|]. split;[exact Found|].
  intros i y Bound Read.
  change (U i < U (locals u 10)) in Bound.
  change (ld64 (heap u) (tier0 145) (add (locals u 6) i) = Ok y) in Read.
  rewrite Back in Bound,Read.
  apply (AguaLPendingRomTrees.extend _ _ _ More).
  exact (Fields i y (Z.lt_trans _ (U (index s)) _ Bound Small) (same_array _ _ _ _ Arr Read)).
Qed.
End AguaLPendingChildFold.
Print Assumptions AguaLPendingChildFold.values AguaLPendingChildFold.next.
