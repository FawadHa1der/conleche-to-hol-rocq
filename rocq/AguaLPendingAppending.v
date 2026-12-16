(** Any actual declaration that increases PEND preserves every old EREC
    word. In particular only declarations with unchanged count need a
    further argument, and a suffix adding one record per declaration
    needs none. The promoted handles of newly inserted records still
    require their own decoding proof. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLErecCiWrites
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLInstallDataFrame
  AguaLInstallFoldOrdered AguaLInstallDeferred AguaLPendingDecode AguaLPendingPool
  AguaLPendingOriginStep AguaLPendingInstalled AguaLPendingInstalledFold
  AguaLPendingArms AguaLPendingPinGuard AguaLPendingSuffix AguaLPendingLoss
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLErecCiWrites
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLInstallFoldOrdered
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingInstalled AguaLPendingInstalledFold
  AguaLPendingArms AguaLPendingSuffix AguaLPendingLoss.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingAppending.
Local Opaque AguaCheckerSourceProgram invoke exec U W decVG.

Lemma tag fuel i v s values last g :
  PoolSmall (heap s) -> Deferred fuel i v s values last g ->
  declWord (heap s) i 1 <> W 6.
Proof.
  intros Small Push.
  destruct (AguaLPendingInstalled.deferred _ _ _ _ _ _ _ _
    (AguaLInstallDataFrame.refl (heap s)) Small Push)
    as (budget & start & answers & action & k & rv & reset & kind & raw & ci & code & vk &
      site & next & src & done & _ & _ & _ & _ & _ & Tag & _ & _ & _ & _ & _ & Eq & _).
  rewrite <- Eq.
  destruct Tag as [[-> _]|[[-> _]|[-> _]]]; intro Same;
    apply (f_equal U) in Same; rewrite !U_W in Same; discriminate.
Qed.

Lemma enqueued fuel i v s values t g :
  PoolSmall (heap s) -> Enqueued fuel i v s values t g ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Size (k & counts & counted & flushes & flushed & scratch & opened & results & action &
    replies & done & _ & Count & Flush & Scratch & Go & _ & _ & Final & Flag & _ &
    budget & tables & grown & pointers & promoted & pushed & copies & copied & drops & dropped &
    Save & _).
  pose proof (call_pool _ _ _ _ _ _ _ Count Size) as A.
  pose proof (call_pool _ _ _ _ _ _ _ Flush A) as B.
  pose proof (call_pool _ _ _ _ _ _ _ Scratch B) as C.
  pose proof (call_pool _ _ _ _ _ _ _ Go C) as D.
  pose proof (pending_dispatch _ _ _ (setLocs opened [6%nat] scratch) _ _ C Go Flag) as Grow.
  pose proof (some_extension _ _ _ _ _ _ (setLocs action [3%nat;4%nat;5%nat] results)
    _ _ D Save) as More.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.enter Scratch) as M.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ flush_allowed Flush) as N.
  pose proof (table_count _ _ _ _ _ Count) as O.
  cbn [heap setLocs setLoc] in M,N,O,Grow,More.
  rewrite M,N,O in Grow. rewrite Final.
  intros j w At. exact (More _ _ (Grow _ _ At)).
Qed.

Theorem pushed fuel i v s values t g :
  PoolSmall (heap s) -> Deferred fuel i v s values t g ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Size Run. pose proof (tag _ _ _ _ _ _ _ Size Run) as NotSix.
  destruct Run as (k & guard & checked & middle & ready & returned & done &
    _ & Start & Guard & _ & Mid & _ & _ & Final & _ & Enqueue).
  rewrite <- Start in Size, NotSix.
  pose proof (AguaLPendingPinGuard.ordinary _ _ _ _ _ Guard (or_introl NotSix)) as Frame.
  pose proof (call_pool _ _ _ _ _ _ _ Guard Size) as Small. rewrite <- Mid in Small.
  pose proof (enqueued _ _ _ _ _ _ _ Small Enqueue) as Grow.
  rewrite Mid,Frame,Start in Grow. rewrite Final. exact Grow.
Qed.

Theorem appending fuel i v s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  pendCount (heap t) <> pendCount (heap s) ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Size Call New.
  destruct (declaration _ _ _ _ _ _ Call) as [_ [Same|[_ (g & _ & Push)]]].
  - contradiction.
  - exact (pushed _ _ _ _ _ _ _ Size Push).
Qed.

Lemma capacity lo hi acc m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  lo + pendCount final <= hi + pendCount m.
Proof.
  intro Order. induction Order as [n a first|
    n limit a first k start returned mid r last Lt Begin Run Tail IH].
  - lia.
  - destruct (declaration _ _ _ _ _ _ Run) as [_ Change].
    rewrite Begin in Change. destruct Change as [Eq|[Eq _]]; lia.
Qed.

Definition UnchangedCases lo hi acc m result final j g index v group :=
  forall n a fuel s values t,
    lo <= n < hi ->
    steps lo n acc m a (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat n);a] s = Ok (values,t) ->
    steps (Datatypes.S n) hi (hd (W 0) values) (heap t) result final ->
    j < pendCount (heap s) -> Stored (heap s) j g index v ->
    PoolSmall (heap s) -> pendCount (heap t) = pendCount (heap s) ->
    Reads (heap s) g group -> Reads (heap t) g group.

Theorem unchanged_cases lo hi acc m result final j g index v group :
  PoolSmall final ->
  UnchangedCases lo hi acc m result final j g index v group ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intros Size Stable n a fuel s values t Range Before Call After At Entry Decode.
  pose proof (prior _ _ _ _ _ _ Call (suffix_size _ _ _ _ _ _ After Size)) as Small.
  destruct (Nat.eq_dec (pendCount (heap t)) (pendCount (heap s))) as [Same|Change].
  - exact (Stable n a fuel s values t Range Before Call After At Entry Small Same Decode).
  - exact (decVG_ext _ _ _ _ (appending _ _ _ _ _ _ Small Call Change) Decode).
Qed.

Theorem full_suffix lo hi acc m result final j g index v group :
  PoolSmall final -> lo + pendCount final = hi + pendCount m ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intros Size Full. apply unchanged_cases; [exact Size|].
  intros n a fuel s values t Range Before Call After At Entry Small Same.
  pose proof (capacity _ _ _ _ _ _ Before) as Left.
  pose proof (capacity _ _ _ _ _ _ After) as Right.
  exfalso. lia.
Qed.
End AguaLPendingAppending.
Print Assumptions AguaLPendingAppending.appending.
Print Assumptions AguaLPendingAppending.unchanged_cases.
Print Assumptions AguaLPendingAppending.full_suffix.
