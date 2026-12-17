(** Scope the obligations to a single promote_n traversal.
    Each premise refers to a genuine command in its call tree.
    Only the identity branch and a selected live cache hit need
    existing persistent name chains. Wrapper calls require stores. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLPendingParamNamesIntern AguaLPendingParamNamesWrapper
  AguaLPendingParamNamesProbe AguaLArenaMemoLayout
  AguaCheckerSourcePart040 AguaCheckerSourcePart042.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaMemoLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesRoutes.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Record root := Start { budget : nat; depth : word; key : word; initial : mem }.
Definition atSite x := Reach "promote_n" (budget x) [depth x;key x] (initial x).
Definition Direct x := forall k s,
  atSite x "promote_n" (Datatypes.S k) (Return [Var 1]) s ->
  AguaLPendingExprRows.Tier (locals s 1) = W 0 ->
  Chain (heap s) (locals s 1).
Definition payload :=
  Ld64 146 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 3))).
Definition memo := AguaLPendingParamNamesProbe.schema.
Definition Hits x := forall k s h,
  atSite x "promote_n" (Datatypes.S k) (Return [payload]) s ->
  AguaLPendingParamNamesProbe.Live memo (heap s) (locals s 3) ->
  memoKey1 memo (heap s) (locals s 3) = locals s 1 ->
  ld64 (heap s) (tier0 146) (add (mul (locals s 3) (W 4)) (W 3)) = Ok h ->
  Chain (heap s) h.
Definition AtWrapper x f es k s vs t :=
  atSite x "pn_arm" (Datatypes.S k) (Call [8%nat] f es) s /\
  exists args, evalArgs es s = Ok args /\ invoke P (exec P k) f args s = Ok (vs,t).
Record Tables x : Prop := TablesAt {
  anon_table : forall k s vs t, AtWrapper x "pi_nanon" [] k s vs t ->
    AguaLPendingParamNamesIntern.Stores (heap s);
  num_table : forall k s vs t, AtWrapper x "pi_nnum" [Var 5;Var 6] k s vs t ->
    AguaLPendingParamNamesIntern.Stores (heap s);
  str_table : forall k s vs t, AtWrapper x "pi_nstr" [Var 5;Var 6;Var 7] k s vs t ->
    AguaLPendingParamNamesWrapper.TextReady (heap s) (locals s 6) (locals s 7)
}.
Lemma outer_code : lookup P "promote_n" = Some AguaCheckerSourceFn1347.
Proof. reflexivity. Qed.
Lemma arm_code : lookup P "pn_arm" = Some AguaCheckerSourceFn1307.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U invoke exec.
Definition Reply x owner k c s r t :=
  atSite x owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) ->
  Chain (heap t) (hd (W 0) (retVal r)).
Definition Outer x k := forall s r t, Reply x "promote_n" k (body AguaCheckerSourceFn1347) s r t.
Definition Arm x k := forall s r t, Reply x "pn_arm" k (body AguaCheckerSourceFn1307) s r t.
Definition Prior (Q : root -> nat -> Prop) x k := forall j, (j < k)%nat -> Q x j.
Lemma down x owner k f fd outputs es s u :
  lookup P f = Some fd ->
  (forall j, (j < k)%nat -> forall a r t, Reply x f j (body fd) a r t) ->
  atSite x owner (Datatypes.S k) (Call outputs f es) s ->
  step P (exec P k) (Call outputs f es) s = Ok (Normal,u) ->
  exists vs t, u = setLocs t outputs vs /\ Chain (heap t) (hd (W 0) vs).
Proof.
  intros Code Known Path Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & vs & t & Args & Call & Last).
  exists vs,t. split;[exact Last|].
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code Call) as (r & endState & Body & Out & Final).
  subst vs t. destruct k as [|j];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  exact (Known j ltac:(lia) _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Code) Body).
Qed.
Lemma pass x owner k test yes tail s :
  atSite x owner (Datatypes.S k) (Seq (Ite test yes Skip) tail) s ->
  evalC test s = Ok false -> atSite x owner (Datatypes.S k) tail s.
Proof.
  intros Path No. eapply Second;[exact Path|]. cbn [step]. rewrite No. reflexivity.
Qed.
Lemma select x owner k test yes tail s r t :
  AguaLPendingMissScope.exits yes = true ->
  Reply x owner k yes s r t -> Reply x owner k tail s r t ->
  Reply x owner k (Seq (Ite test yes Skip) tail) s r t.
Proof.
  intros Exits Chosen Next Path Run.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Run Exits) as [[Test Go]|[Test Go]].
  - exact (Chosen (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Test) Go).
  - exact (Next (pass _ _ _ _ _ _ _ Path Test) Go).
Qed.
Lemma permit x owner k test tail s r t :
  Reply x owner k tail s r t ->
  Reply x owner k (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s r t.
Proof.
  intros Next Path Run.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Run) as [Test Go].
  exact (Next (pass _ _ _ _ _ _ _ Path Test) Go).
Qed.
Lemma set_reg x owner k i e tail s r t :
  (forall u, Reply x owner k tail u r t) ->
  Reply x owner k (Seq (Assign i e) tail) s r t.
Proof.
  intros Next Path Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[sig mid] [FirstStep Rest]].
  destruct (bind_ok FirstStep) as [v [_ Done]]. injection Done as Flag Last. subst sig.
  exact (Next mid (@Second _ _ _ _ _ _ _ _ _ _ Path FirstStep) Rest).
Qed.
End AguaLPendingParamNamesRoutes.
