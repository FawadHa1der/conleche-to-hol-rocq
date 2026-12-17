(** The three exit conditions all publish the prefix accumulated by
    the actual loop. The live and prelude parsers differ only in the
    byte source and number scanner. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPool AguaLFrontUniversePutCode AguaLPendingExprRows AguaLPendingPinReadLevel
  AguaLPendingChildRead AguaLPendingSliceNumbers AguaLPendingSliceCount AguaLPendingSliceCopies
  AguaLPendingTempListAfterRomCopy AguaLPendingTempListAfterColumn
  AguaLPendingTempListAfterParseFrame AguaLPendingTempListAfterListStores
  AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPool AguaLFrontUniversePutCode AguaLPendingSliceNumbers
  AguaLPendingTempListAfterRomCopy AguaLPendingTempListAfterColumn
  AguaLPendingTempListAfterParseFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterParseLoop.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram U W exec invoke evalBin.
Lemma number k num read s r t : helper num = true -> helper read = true ->
  Held s -> step P (exec P k) (universePutNumber num read "level_get") s = Ok (r,t) ->
  Reply r t.
Proof.
  intros Num Read Start Run. unfold universePutNumber in Run.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run) as (a & Count & Check).
  pose proof (called _ _ _ _ _ _ Num (or_introl eq_refl) Start Count) as A.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Check eq_refl) as [[_ Exit]|[_ Tail]].
  - exact (finish _ _ _ _ A Exit).
  - destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Tail) as (b & Parse & Guard).
    pose proof (called _ _ _ _ _ _ Read (or_intror (or_introl eq_refl)) A Parse) as B.
    pose proof (AguaLPendingChildRead.guard _ _ _ _ _ _ _ Guard) as Rest.
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Rest) as (c & Fetch & Store).
    destruct (get _ _ _ _ B Fetch) as [C Small].
    exact (append _ _ _ _ C Small Store).
Qed.
Lemma iteration k limit b num read s r t : helper num = true -> helper read = true ->
  Held s -> step P (exec P k) (scan limit b num read) s = Ok (r,t) -> Reply r t.
Proof.
  intros Num Read Start Run. unfold scan in Run.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Run eq_refl) as [[_ Exit]|[_ ReadByte]].
  - exact (finish _ _ _ _ Start Exit).
  - destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ ReadByte) as (v & _ & Check).
    pose proof (temporary s 4%nat v (or_intror (or_introl eq_refl)) Start) as Next.
    destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Check eq_refl) as [[_ Exit]|[_ Branch]].
    + exact (finish _ _ _ _ Next Exit).
    + cbn [step] in Branch. destruct (bind_ok Branch) as [digit [_ Chosen]]. destruct digit.
      * exact (number _ _ _ _ _ _ Num Read Next Chosen).
      * cbn [step evalE bind] in Chosen. injection Chosen as Flag End. subst r t.
        apply temporary;[left;reflexivity|exact Next].
Qed.
Definition Done r t := exists o n, r = Returned [o;n] /\ Prefix (heap t) o n.
Definition forever c := While (Compare Eq (Const (W 0)) (Const (W 0))) c.
Local Opaque scan.
Lemma loop k limit b num read s r t : helper num = true -> helper read = true ->
  Held s -> step P (exec P k) (forever (scan limit b num read)) s = Ok (r,t) ->
  Done r t.
Proof.
  intros Num Read. revert s. induction k as [|k IH];intros s Start Run.
  all: unfold forever in Run;cbn [step evalC evalE evalCmp bind] in Run;
    rewrite X64Words.eqb_refl in Run;cbn [bind] in Run.
  all: destruct (bind_ok Run) as [[flag mid] [Body Rest]];
    pose proof (iteration _ _ _ _ _ _ _ _ Num Read Start Body) as Exit;
    destruct flag as [| |vs];cbn [bind] in Rest.
  - rewrite exec_zero in Rest. discriminate.
  - exact (False_rect _ Exit).
  - injection Rest as Flag Last. subst r t. destruct Exit as (o & n & Same & Width).
    subst vs. exists o,n. exact (conj eq_refl Width).
  - rewrite exec_unroll in Rest. exact (IH mid Exit Rest).
  - exact (False_rect _ Exit).
  - injection Rest as Flag Last. subst r t. destruct Exit as (o & n & Same & Width).
    subst vs. exists o,n. exact (conj eq_refl Width).
Qed.
Lemma body_run k limit b num read s r t : helper num = true -> helper read = true ->
  Column (heap s) -> locals s 3 = W 0 ->
  step P (exec P k) (levels limit b num read) s = Ok (r,t) ->
  Done r t.
Proof.
  intros Num Read Start Zero Run.
  unfold levels,AguaLPendingSliceCount.setup,AguaLPendingSliceCopies.size_guard in Run.
  destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ Run) as (o & _ & A).
  destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ A) as (x & Tier & B).
  destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ B) as (y & Index & C).
  change (Ok (poolTier o) = Ok x) in Tier. injection Tier as Eq. subst x.
  change (Ok (poolIndex o) = Ok y) in Index. injection Index as Eq. subst y.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ C) as [_ D].
  destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ D) as (v & _ & Tail).
  set (mid := setLoc (setLoc (setLoc (setLoc s 2 o) 8 (poolTier o)) 9 (poolIndex o)) 1 v) in *.
  assert (Ready : Held mid).
  { split;[reflexivity|]. split;[reflexivity|]. split;[exact Start|].
    change (Prefix (heap s) o (locals s 3)). rewrite Zero. apply empty. }
  cbn [step] in Tail. destruct (bind_ok Tail) as [[flag last] [Work Result]].
  destruct (loop k limit b num read mid flag last Num Read Ready Work) as (base & n & Flag & Width).
  subst flag. injection Result as Signal End. subst r t. exists base,n. exact (conj eq_refl Width).
Qed.
Theorem parse k f x s vs t :
  AguaLPendingTempListAfterListStores.parser f -> Column (heap s) ->
  invoke P (exec P k) f [x] s = Ok (vs,t) ->
  exists o n, vs = [o;n] /\ Prefix (heap t) o n.
Proof.
  intros Which Start Call.
  assert (Source : exists limit b num read, helper num = true /\ helper read = true /\
    lookup P f = Some (FunDecl 1 10 (levels limit b num read))).
  { destruct Which as [->| ->].
    - exists (Len8 243),(Ld8 243 (Var 1)),"num_end","read_nat".
      exact (conj eq_refl (conj eq_refl live_list)).
    - exists (Const (W 15700)),(Ldc AguaCheckerSourceData0010 (Var 1)),"pre_num_end","pre_read_nat".
      exact (conj eq_refl (conj eq_refl rom_list)). }
  destruct Source as (limit & b & num & read & Num & Read & Lookup).
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Call) as (r & last & Body & Values & End).
  subst vs t. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  destruct (body_run k limit b num read (State (heap s) (localsInit [x])) r last
    Num Read Start eq_refl Body) as (o & n & Flag & Width).
  subst r. exists o,n. exact (conj eq_refl Width).
Qed.
End AguaLPendingTempListAfterParseLoop.
Print Assumptions AguaLPendingTempListAfterParseLoop.iteration
  AguaLPendingTempListAfterParseLoop.loop AguaLPendingTempListAfterParseLoop.parse.
