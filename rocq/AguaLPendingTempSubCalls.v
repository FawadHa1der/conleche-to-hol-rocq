(** Call transitions in lp_substl. Preserve the other child, all argument
    registers and the original binary tag through the recursive calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLReadOnlyCalls AguaLPendingExprRows AguaLPendingPinReadLevel AguaLPendingWorkerLevelRead
  AguaLPendingTempHandles AguaLPendingTempReads AguaLPendingTempLookup
  AguaLPendingTempSubFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLReadOnlyCalls
  AguaLPendingTempHandles AguaLPendingTempSubFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSubCalls.
Module R := AguaLPendingTempReads.
Module V := AguaLPendingTempLookup.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingPinReadLevel.
Module L := AguaLPendingWorkerLevelRead.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram U W add invoke exec X64Words.eqb.
Definition Vector s := V.Span (heap s) (locals s 3) (locals s 4).
Definition Sub k := forall xs s vs t,
  R.Succ (heap s) -> V.Span (heap s) (localsInit xs 3) (localsInit xs 4) ->
  Handle (heap s) (localsInit xs 0) ->
  invoke P (exec P k) "lp_substl" xs s = Ok (vs,t) ->
  Keep (heap s) (heap t) /\ Handle (heap t) (hd (W 0) vs).

Lemma descend k j i s t :
  Sub k -> R.Succ (heap s) -> Vector s -> Handle (heap s) (locals s i) ->
  step P (exec P k) (Call [j] "lp_substl" [Var i;Var 1;Var 2;Var 3;Var 4]) s = Ok (Normal,t) ->
  Keep (heap s) (heap t) /\ Handle (heap t) (locals t j) /\
  forall n, Nat.eqb n j = false -> locals t n = locals s n.
Proof.
  intros IH Width Span Input Run.
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & u & Eval & Call & Last).
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst xs t.
  destruct (IH [locals s i;locals s 1;locals s 2;locals s 3;locals s 4] s vs u Width Span Input Call) as [Keep0 Tree]. split;[exact Keep0|].
  cbn [setLocs setLoc heap locals]. rewrite Nat.eqb_refl.
  split;[exact Tree|]. intros n Other. rewrite Other,(@invoke_locals _ _ _ _ _ _ _ Call).
  reflexivity.
Qed.
Lemma node k s t :
  R.Succ (heap s) -> Vector s -> Handle (heap s) (locals s 0) ->
  step P (exec P k) (Call [5%nat;6%nat;7%nat] "lv_node" [Var 0]) s = Ok (Normal,t) ->
  heap t = heap s /\ Vector t /\ Handle (heap t) (locals t 0) /\
  (locals t 5 <> W 4 -> Handle (heap t) (locals t 6) /\ Handle (heap t) (locals t 7)).
Proof.
  intros Width Span Input Run.
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & u & Eval & Call & Last).
  change (Ok [locals s 0] = Ok xs) in Eval. injection Eval as Eq. subst xs t.
  pose proof (read_only_call L.nodeReader P _ "lv_node" _ _ _ _
    (read_only_program_closed _ _ L.nodeRead) eq_refl Call) as Same. subst u.
  exact (conj eq_refl (conj Span (conj Input (R.read _ _ _ _ _ Input Width Call)))).
Qed.
Lemma simple k j s r t :
  Handle (heap s) (locals s j) ->
  step P (exec P k) (Return [Var j]) s = Ok (r,t) -> Reply (heap s) r t.
Proof.
  intros Input Run. cbn [step evalArgs evalE bind] in Run.
  injection Run as Flag Last. subst r t. exact (conj (unchanged _) Input).
Qed.
Lemma param k s r t :
  Vector s -> Handle (heap s) (locals s 0) ->
  step P (exec P k)
    (Seq (Call [10%nat;11%nat] "lp_lookup" [Var 1;Var 2;Var 3;Var 4;Var 6])
      (Seq (Ite (Compare Ne (Var 10) (Const (W 0))) (Return [Var 11]) Skip)
        (Return [Var 0]))) s = Ok (r,t) ->
  Reply (heap s) r t.
Proof.
  intros Span Input Run.
  destruct (D.after _ _ _ _ _ _ _ _ Run) as (mid & First & Rest).
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & u & Eval & Call & Last).
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst xs mid.
  destruct (V.call k [locals s 1;locals s 2;locals s 3;locals s 4;locals s 6] s vs u Span Call) as [Same Narrow]. subst u.
  destruct (E.choose _ _ _ _ _ _ _ Rest eq_refl) as [[_ Hit]|[_ Miss]].
  - refine (simple _ _ _ _ _ _ Hit). exact (Small _ _ Narrow).
  - refine (simple _ _ _ _ _ _ Miss). exact Input.
Qed.
Lemma finish k e f g s r t tag a b :
  evalArgs [e;f;g] s = Ok [tag;a;b] ->
  tag <> W 4 -> Handle (heap s) a -> Handle (heap s) b ->
  step P (exec P k) (Seq (Call [8%nat] "lh_mk" [e;f;g]) (Return [Var 8])) s = Ok (r,t) ->
  Reply (heap s) r t.
Proof.
  intros Args Diff A B Run.
  destruct (D.after _ _ _ _ _ _ _ _ Run) as (mid & First & Rest).
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & u & Eval & Call & Last).
  rewrite Args in Eval. injection Eval as Eq. subst xs mid.
  cbn [step evalArgs evalE bind] in Rest. injection Rest as Flag End. subst r t.
  exact (made _ _ _ _ _ _ _ Diff A B Call).
Qed.
Lemma prior m s r t :
  Keep m (heap s) -> Reply (heap s) r t -> Reply m r t.
Proof. intros Start [After Tree]. exact (conj (compose _ _ _ Start After) Tree). Qed.
End AguaLPendingTempSubCalls.
Print Assumptions AguaLPendingTempSubCalls.descend AguaLPendingTempSubCalls.node.
