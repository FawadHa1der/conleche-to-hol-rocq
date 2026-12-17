(** The sl_memo branch of the sort-key proof. On a miss the worker
    checks the level width before the second probe. On a hit the selected
    live slot has the original key and a zero second key. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingExprRows
  AguaLPendingPinReadLevel AguaLPendingMemoSortHits AguaLPendingTempHandles
  AguaLPendingTempIntern AguaLPendingTempSortPath AguaLPendingTempSortOrigins
  AguaLPendingTempSortKeys AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontIdGet AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSortMemo.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module M := AguaLPendingMemoSortHits.
Module D := AguaLPendingPinReadLevel.
Module O := AguaLPendingTempSortOrigins.
Module T := AguaLPendingTempSortPath.
Local Opaque AguaCheckerSourceProgram W U invoke exec ld64.

Definition Slot m key := forall j, M.Live m j -> memoKey1 M.schema m j = key ->
  Low (memoValue M.schema m j).
Lemma memo k s args vs t :
  Slot (heap s) (localsInit args 0) ->
  invoke P (exec P k) "sl_memo" args s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros Cache Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ M.code Run) as (r & last & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1515] in Body.
  destruct (D.after _ _ _ _ _ _ _ _ Body) as (mid & Find & Rest).
  destruct (E.choose _ _ _ _ _ _ _ Rest eq_refl) as [[Test Hit]|[_ Miss]].
  - destruct (M.selected _ _ _ Find Test) as (Heap & Live & Key).
    cbn [step] in Hit. destruct (bind_ok Hit) as (values & Args & Done).
    change (bind (ld64 (heap mid) (tier0 53) (M.address mid))
      (fun x => Ok [x]) = Ok values) in Args.
    destruct (bind_ok Args) as [x [Read Value]]. injection Value as Eq. subst values.
    injection Done as Flag End. subst r.
    change (Low x). rewrite <- (front_id_ld64 _ _ _ _ Read), Heap.
    exact (Cache _ Live Key).
  - destruct (D.after _ _ _ _ _ _ _ _ Miss) as (a & _ & Guard).
    destruct (E.guard _ _ _ _ _ _ Guard) as [Bound Calls].
    change (Ok (U (W 4294967296) <=? U (locals a 8)) = Ok false) in Bound.
    injection Bound as Narrow. rewrite AguaLPendingTempIntern.limit in Narrow.
    destruct (D.after _ _ _ _ _ _ _ _ Calls) as (b & Again & Put).
    destruct (D.called _ _ _ _ _ _ Again) as (xs & reply & u & _ & Probe & First).
    destruct (D.after _ _ _ _ _ _ _ _ Put) as (c & Store & Result).
    destruct (D.called _ _ _ _ _ _ Store) as (ys & out & w & _ & Write & Second).
    cbn [step evalArgs evalE bind] in Result. injection Result as Flag Final. subst r.
    change (Low (locals c 8)). rewrite Second. change (Low (locals w 8)). rewrite (@invoke_locals _ _ _ _ _ _ _ Write).
    rewrite First. change (Low (locals u 8)). rewrite (@invoke_locals _ _ _ _ _ _ _ Probe).
    exact (proj1 (Z.leb_gt _ _) Narrow).
Qed.
Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Definition Slots := forall k x es s args,
  site "lp_go" (Datatypes.S k) (Call [x] "sl_memo" es) s ->
  evalArgs es s = Ok args -> Slot (heap s) (localsInit args 0).
Definition Constructors := forall owner k x f es s args vs t,
  O.Producer owner f -> (f = "intern_succ" \/ f = "intern_imax") ->
  site owner (Datatypes.S k) (Call [x] f es) s ->
  evalArgs es s = Ok args ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Low (hd (W 0) vs).
Lemma producers : Constructors -> Slots -> O.Results root fuel actual initial.
Proof.
  intros Make Lookup owner k x f es s args vs t Kind Path Eval Call.
  pose proof Kind as [[Succ _]|[[IMax _]|[Memo Lp]]].
  - exact (Make _ _ _ _ _ _ _ _ _ Kind (or_introl Succ) Path Eval Call).
  - exact (Make _ _ _ _ _ _ _ _ _ Kind (or_intror IMax) Path Eval Call).
  - subst f owner. exact (memo _ _ _ _ _ (Lookup _ _ _ _ _ Path Eval) Call).
Qed.
Theorem keys : ordinary root = true -> T.LowRows initial ->
  Constructors -> Slots -> T.Keys root fuel actual initial.
Proof.
  intros Active Start Make Cache.
  exact (AguaLPendingTempSortKeys.keys _ _ _ _ (producers Make Cache) Active Start).
Qed.
End Route.
End AguaLPendingTempSortMemo.
Print Assumptions AguaLPendingTempSortMemo.memo AguaLPendingTempSortMemo.keys.
