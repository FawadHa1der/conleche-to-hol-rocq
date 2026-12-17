(** On an actual pn_arm branch, consume the parent just
    returned by recursive promotion before calling the wrapper.
    No invariant on the intermediate return is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLPendingParamNamesRoutes AguaLPendingParamNamesWrapper
  AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLPendingParamNamesRoutes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesArm.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Local Opaque AguaCheckerSourceProgram W U invoke exec.
Section Walk.
Variable x : root.
Variable Available : Tables x.
Local Notation Here := (Reply x "pn_arm").
Lemma finish k f es s r t :
  (forall args vs u,
    AtWrapper x f es k s vs u -> evalArgs es s = Ok args ->
    invoke P (exec P k) f args s = Ok (vs,u) ->
    Chain (heap u) (hd (W 0) vs)) ->
  Here k (Seq (Call [8%nat] f es) (Return [Var 8])) s r t.
Proof.
  intros Step Path Run.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run) as (u & Invoke & Done).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Invoke)
    as (args & vs & after & Args & Call & Last).
  assert (At : AtWrapper x f es k s vs after).
  { split;[exact (@First _ _ _ _ _ _ _ _ _ Path)|]. exists args. exact (conj Args Call). }
  cbn [step evalArgs evalE bind] in Done. injection Done as Flag End. subst r t u.
  exact (Step _ _ _ At Args Call).
Qed.
Lemma child k es tail s r t :
  Prior Outer x k ->
  (forall u, Chain (heap u) (locals u 5) -> Here k tail u r t) ->
  Here k (Seq (Call [5%nat] "promote_n" es) tail) s r t.
Proof.
  intros Known Next Path Run.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run) as (u & Invoke & Done).
  destruct (down x "pn_arm" k _ _ _ _ _ _ outer_code Known
    (@First _ _ _ _ _ _ _ _ _ Path) Invoke) as (vs & after & Last & Parent).
  subst u. exact (Next (setLocs after [5%nat] vs) Parent (@Second _ _ _ _ _ _ _ _ _ _ Path Invoke) Done).
Qed.
Lemma anon k s r t :
  Here k (Seq (Call [8%nat] "pi_nanon" []) (Return [Var 8])) s r t.
Proof.
  apply finish. intros args vs u Path Eval Run. cbn [evalArgs] in Eval.
  injection Eval as Empty. subst args.
  exact (AguaLPendingParamNamesWrapper.anon _ _ _ _ (anon_table _ Available _ _ _ _ Path) Run).
Qed.
Lemma number k s r t :
  Chain (heap s) (locals s 5) ->
  Here k (Seq (Call [8%nat] "pi_nnum" [Var 5;Var 6]) (Return [Var 8])) s r t.
Proof.
  intro Parent. apply finish. intros args vs u Path Eval Run.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Args. subst args.
  exact (AguaLPendingParamNamesWrapper.num _ _ _ _ _ _ (num_table _ Available _ _ _ _ Path) Parent Run).
Qed.
Lemma string_case k s r t :
  Chain (heap s) (locals s 5) ->
  Here k (Seq (Call [8%nat] "pi_nstr" [Var 5;Var 6;Var 7]) (Return [Var 8])) s r t.
Proof.
  intro Parent. apply finish. intros args vs u Path Eval Run.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Args. subst args.
  exact (AguaLPendingParamNamesWrapper.str _ _ _ _ _ _ _ (str_table _ Available _ _ _ _ Path) Parent Run).
Qed.
Theorem body_read k : Prior Outer x k -> Arm x k.
Proof.
  intros IH s r t. cbn [body AguaCheckerSourceFn1307].
  do 3 (apply set_reg;intro). apply permit. apply permit.
  apply select;[reflexivity|apply permit;apply anon|].
  apply select;[reflexivity| |].
  - apply permit. do 3 (apply set_reg;intro).
    apply child;[exact IH|]. intro. apply string_case.
  - apply select;[reflexivity| |].
    + apply permit. do 2 (apply set_reg;intro).
      apply child;[exact IH|]. intro. apply number.
    + intros _ Bad. discriminate Bad.
Qed.
End Walk.
End AguaLPendingParamNamesArm.
