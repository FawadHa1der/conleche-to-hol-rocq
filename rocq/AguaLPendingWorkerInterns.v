(** For the complete worker only the level operands of three interner
    families require input observations. There are no expression, list,
    parameter or zero interner obligations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLPendingLqPath AguaLPendingPinWrites AguaLPendingWorkerInternerFrame
  AguaCheckerSourceProgram AguaLPendingWorkerInternerViews
  AguaLPendingWorkerLeafEffects AguaLPendingWorkerGraphEffects.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLPendingLqPath AguaLPendingPinWrites AguaLPendingWorkerInternerFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerInterns.
Local Notation P := AguaCheckerSourceProgram.

Module E := AguaLPendingWorkerLeafEffects.
Module G := AguaLPendingWorkerGraphEffects.
Local Opaque AguaCheckerSourceProgram exec invoke W U.

Lemma records c k values s replies t :
  Covered c ->
  invoke P (exec P k) (intern c) values s = Ok (replies,t) ->
  E.InternReads c (heap s) values (heap t).
Proof.
  intros Family Run.
  destruct (AguaLPendingWorkerInternerViews.stable c k values s replies t Family Run)
    as [Tags [Expr Lists]].
  destruct c; first [exact Expr|exact Lists|exact (conj Tags Expr)|
    destruct Family as [Kind|Eq];discriminate].
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Children :=
  forall owner k outputs c args s values replies t,
    (c = CSucc \/ c = CMax \/ c = CIMax) ->
    site owner (Datatypes.S k) (Call outputs (intern c) args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) (intern c) values s = Ok (replies,t) ->
    forall x, In x values -> E.Present (heap s) x.

Lemma levels c values m t :
  (c = CSucc \/ c = CMax \/ c = CIMax) ->
  List.length values = arity c ->
  (forall x, In x values -> E.Present m x) -> E.InternReads c m values t.
Proof.
  intros [Same|[Same|Same]] Len All; subst c; cbn [arity] in Len.
  - destruct values as [|a [|b rest]]; try discriminate Len.
    exact (All a (or_introl eq_refl)).
  - destruct values as [|a [|b [|d rest]]]; try discriminate Len.
    exact (conj (All a (or_introl eq_refl)) (All b (or_intror (or_introl eq_refl)))).
  - destruct values as [|a [|b [|d rest]]]; try discriminate Len.
    exact (conj (All a (or_introl eq_refl)) (All b (or_intror (or_introl eq_refl)))).
Qed.
Lemma partition c : valid c = true -> c <> CZero -> c <> CParam ->
  Covered c \/ (c = CSucc \/ c = CMax \/ c = CIMax).
Proof.
  intros Kind A B. destruct c; first [discriminate Kind|left;left;reflexivity|
    left;right;reflexivity|right;left;reflexivity|right;right;left;reflexivity|
    right;right;right;reflexivity|exfalso;apply A;reflexivity|exfalso;apply B;reflexivity].
Qed.
Theorem interns : Children -> E.Interns root fuel actual initial.
Proof.
  intros Inputs owner k outputs c args s values replies t Valid Zero Param Path Args Run.
  destruct (partition c Valid Zero Param) as [Family|Level].
  - exact (records _ _ _ _ _ _ Family Run).
  - exact (levels c _ _ _ Level
      (AguaLPendingWorkerInternerFrame.size c _ _ _ _ _ _ _ _ _ _ Path Args)
      (Inputs _ _ _ _ _ _ _ _ _ Level Path Args Run)).
Qed.

Theorem required base :
  Children -> E.Pools root fuel actual initial ->
  G.Misses root fuel actual initial base ->
  G.Required root fuel actual initial base.
Proof.
  intros Child Pool Miss.
  exact (E.required root fuel actual initial base (interns Child) Pool Miss).
Qed.
End Root.
End AguaLPendingWorkerInterns.
