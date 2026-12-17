(** On the check_a path the reserved descriptor is empty and every
    spn_ls caller writes a narrow vector. A producer need not return
    successfully for this argument about a reached call prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingPoolLists AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaLPendingPersistentCode AguaLPendingWorkerPoolCursor
  AguaLPendingTempListPublish AguaLPendingTempListCopy AguaLPendingTempListFresh
  AguaLPendingTempHandles AguaLPendingTempListProducers AguaLPendingLqPath
  AguaLPendingSliceBypass AguaCheckerSourcePart025
  AguaLPendingTempListAfterCopy AguaLPendingTempListAfterSpans.
Import AguaLPendingLqPath AguaLPendingTempListProducers.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingPoolLists
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterProducers.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U.
Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac proceed t H := split;[apply trivial;reflexivity|];intros t H.
Local Ltac next t H :=
  let Eq := fresh "Eq" in reduce_body H; injection H as Eq; subst t.
Local Ltac begin_read m H t :=
  reduce_body H;
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read;
    reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; next t H.

(** Extract each successful guard from its actual step before
    reducing expressions. Intermediate assignments can then be
    evaluated by conversion, independently of the syntax left by cbn. *)
Local Lemma pass k test tail s :
  (evalC test s = Ok false -> Scope k tail s) ->
  Scope k (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test; cbn [step evalE bind] in Run;
    [discriminate Run| |discriminate Run].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Local Lemma copied k tail s :
  (forall ws mid,
    run P k "spn_pool" [locals s 0;locals s 2;locals s 1] (heap s) = Ok (ws,mid) ->
    Scope k tail (setLocs (State mid (locals s)) [3%nat] ws)) ->
  Scope k (Seq (Call [3%nat] "spn_pool" [Var 0;Var 2;Var 1]) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step evalArgs evalE bind] in Run.
  rewrite invoke_from_run in Run.
  destruct (run P k "spn_pool" [locals s 0;locals s 2;locals s 1] (heap s))
    as [[ws mid]|err] eqn:Call; [|discriminate Run].
  injection Run as End. subst t. apply (Later ws mid). first [exact Call | reflexivity].
Qed.

Local Lemma committed k e tail s x :
  evalE e s = Ok x ->
  Scope k tail (setHeap s (set64 (heap s) (tier0 1) (W 0) x)) ->
  Scope k (Seq (St64 1 (Const (W 0)) e) tail) s.
Proof.
  intros Value Later. proceed t Run. cbn [step] in Run. rewrite Value in Run.
  cbn [evalE bind] in Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))); [|discriminate Run].
  injection Run as End. subst t. exact Later.
Qed.

Local Lemma delivered k outputs es tail s o n :
  quiet tail = true -> evalArgs es s = Ok [o;n] ->
  Payload (heap s) o n ->
  Scope k (Seq (Call outputs "intern_ls" es) tail) s.
Proof.
  intros Quiet Eval Fit. split;[|intros;apply trivial;exact Quiet].
  intros _ a b Actual. rewrite Eval in Actual. injection Actual as A B. subst a b. exact Fit.
Qed.

Lemma many k m args :
  AguaLPendingTempListCopy.Span m (localsInit args 0) (localsInit args 1) ->
  Scope k (body AguaCheckerSourceFn1531) (State m (localsInit args)).
Proof.
  intro Vector. cbn [body AguaCheckerSourceFn1531].
  proceed a StepA. begin_read m StepA a. proceed b StepB. next b StepB. proceed c StepC. next c StepC.
  apply pass. intros _. apply pass. intros _.
  apply copied. intros ws mid Write.
  change (run P k "spn_pool" [localsInit args 0;poolTop m;localsInit args 1] m = Ok (ws,mid)) in Write.
  apply committed with (x := add (poolTop m) (localsInit args 1)); [reflexivity|].
  apply delivered with (o := poolTop m) (n := localsInit args 1); [reflexivity|reflexivity|].
  change (Payload (set64 mid (tier0 1) (W 0) (add (poolTop m) (localsInit args 1)))
    (poolTop m) (localsInit args 1)).
  apply AguaLPendingTempListCopy.publish.
  exact (proj2 (AguaLPendingTempListAfterCopy.copy _ _ _ _ _ _ _ Write Vector)).
Qed.

Lemma empty k s : Scope k (body AguaCheckerSourceFn0830) s.
Proof.
  cbn [body AguaCheckerSourceFn0830].
  do 3 (split;[apply trivial;reflexivity|];intros ? _).
  apply delivered with (o := W 0) (n := W 0); [reflexivity|reflexivity|constructor].
Qed.

Section Root.
Variable fuel : nat.
Variable initial : mem.
Local Notation site := (Reach "check_a" fuel [W 0] initial).
Definition At owner n c s :=
  (owner = "spn_ls" \/ owner = "intern_reserved_pins") ->
  match n with O => True | Datatypes.S k => Scope k c s end.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - intros [Bad|Bad];discriminate Bad.
  - intro Which. exact (proj1 (IH Which)).
  - intro Which. exact (proj2 (IH Which) mid Prefix).
  - intro Which. specialize (IH Which value Guard). destruct value;exact IH.
  - intro Which. exact (IH Which k s).
  - intro Which. destruct k;[exact I|exact (IH Which)].
  - intros [Which|Which];subst f;destruct k as [|k];try exact I.
    + rewrite AguaLPendingPoolLists.lists_code in Lookup. injection Lookup as Eq. subst fd.
      exact (many k (heap s) values
        (AguaLPendingTempListAfterSpans.span fuel initial owner _ outputs args s values Path Args)).
    + rewrite AguaLPendingSliceBypass.reserve in Lookup. injection Lookup as Eq. subst fd.
      exact (empty k _).
Qed.
Theorem ready owner k outputs args s o n :
  owner = "spn_ls" \/ owner = "intern_reserved_pins" ->
  site owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] ->
  Payload (heap s) o n.
Proof.
  intros Which Path Eval.
  exact (path _ _ _ _ Path Which eq_refl o n Eval).
Qed.
End Root.
End AguaLPendingTempListAfterProducers.
Print Assumptions AguaLPendingTempListAfterProducers.many
  AguaLPendingTempListAfterProducers.ready.
