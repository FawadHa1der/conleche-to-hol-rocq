(** A successful pl_arm ends with precisely one of five wrappers.
    Width follows from the selected constructor's physical table at
    that reached call. No width premise is used for the recursive
    children or for the other four families. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingPinReadLevel AguaLPendingExprRows AguaLPendingMissScope
  AguaLPendingTempListPiStore AguaLPendingTempListPiWrapper
  AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingTempListPiStore AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiArm.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module E := AguaLPendingExprRows.
Lemma code : lookup P "pl_arm" = Some AguaCheckerSourceFn1298.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U invoke exec ld64.
Section Loaded.
Variable fuel : nat.
Variable initial : mem.
Local Notation At := (site fuel initial).
Definition Tables := forall f k es s xs vs t,
  At "pl_arm" (Datatypes.S k) (Call [7%nat] (wrapper f) es) s ->
  evalArgs es s = Ok xs ->
  invoke P (exec P k) (wrapper f) xs s = Ok (vs,t) ->
  Before f (heap s).
Hypothesis Available : Tables.

Definition Reply k c s r t :=
  At "pl_arm" (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) -> Low (hd (W 0) (retVal r)).
Lemma finish f k es s r t :
  Reply k (Seq (Call [7%nat] (wrapper f) es) (Return [Var 7])) s r t.
Proof.
  intros Path Run. destruct (D.after _ _ _ _ _ _ _ _ Run) as (u & Invoke & Done).
  destruct (D.called _ _ _ _ _ _ Invoke) as (xs & vs & mid & Args & Call & Last).
  pose proof (Available f k es s xs vs mid (@First _ _ _ _ _ _ _ _ _ Path) Args Call) as Store.
  cbn [step evalArgs evalE bind] in Done. injection Done as Flag End. subst r u.
  exact (AguaLPendingTempListPiWrapper.low _ _ _ _ _ _ Store Call).
Qed.
Lemma skip_call k xs name es tail s r t :
  (forall u, Reply k tail u r t) ->
  Reply k (Seq (Call xs name es) tail) s r t.
Proof.
  intros Next Path Run. destruct (D.after _ _ _ _ _ _ _ _ Run) as (u & FirstCall & Done).
  exact (Next u (@Second _ _ _ _ _ _ _ _ _ _ Path FirstCall) Done).
Qed.
Lemma select k test yes tail s r t :
  AguaLPendingMissScope.exits yes = true ->
  Reply k yes s r t -> Reply k tail s r t ->
  Reply k (Seq (Ite test yes Skip) tail) s r t.
Proof.
  intros Ends Chosen Next Path Run.
  destruct (E.choose _ _ _ _ _ _ _ Run Ends) as [[Test Execute]|[Test Execute]].
  - exact (Chosen (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Test) Execute).
  - refine (Next _ Execute). eapply Second;[exact Path|].
    cbn [step]. rewrite Test. reflexivity.
Qed.
Lemma body_low k s r t :
  Reply k (body AguaCheckerSourceFn1298) s r t.
Proof.
  cbn [body AguaCheckerSourceFn1298]. intros Path Run.
  destruct (E.guard _ _ _ _ _ _ Run) as [Test Execute].
  assert (Rest : forall tail,
      At "pl_arm" (Datatypes.S k)
        (Seq (Ite (Compare Ult (Const (W 4294967295)) (Var 1)) (Stop (Const (W 0))) Skip) tail) s ->
      At "pl_arm" (Datatypes.S k) tail s).
  { intros tail Start. eapply Second;[exact Start|]. cbn [step]. rewrite Test. reflexivity. }
  pose proof (Rest _ Path) as Tail.
  clear Rest Run Path.
  lazymatch type of Execute with
  | step _ _ ?program _ = _ =>
    cut (Reply k program s r t);[intro Safe;exact (Safe Tail Execute)|]
  end.
  apply skip_call. intro u.
  apply select;[reflexivity|apply (finish Zero)|].
  apply select;[reflexivity|apply skip_call;intro;apply (finish Succ)|].
  apply select;[reflexivity|apply skip_call;intro;apply skip_call;intro;apply (finish Max)|].
  apply select;[reflexivity|apply skip_call;intro;apply skip_call;intro;apply (finish IMax)|].
  apply select;[reflexivity|apply skip_call;intro;apply (finish Param)|].
  intros _ Bad. discriminate Bad.
Qed.
Theorem result k outputs args s values replies t :
  At "promote_l" (Datatypes.S k) (Call outputs "pl_arm" args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) "pl_arm" values s = Ok (replies,t) ->
  Low (hd (W 0) replies).
Proof.
  intros Path Args Run. destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
    as (r & last & Body & Replies & _).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  subst replies. rewrite exec_unroll in Body.
  exact (body_low _ _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args code) Body).
Qed.
End Loaded.
End AguaLPendingTempListPiArm.
Print Assumptions AguaLPendingTempListPiArm.result.
