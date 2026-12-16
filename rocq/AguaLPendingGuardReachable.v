(** Tie the physical copy and readback to the theorem branch of
    CoreCalls.Inner. None of the premises for individual traversals
    quantify over synthetic copies or over cache states between the
    entry and the successful four-stage chain. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax SourceIndex SourceCheckerSplit BlockInstall
  LevelCompare CachedPending CachedState CachedCoreCalls CachedExecutable
  CachedIndexedValues CachedGuards X64Words AguaL AguaLEnvRec AguaLArenaHandle
  AguaLArenaNameLevelState AguaLArenaUniverseListPhysical AguaLArenaExprObservation
  AguaLArenaMemoFindFunction AguaLFrontNameMeaning AguaLFrontUtf8Syntax
  AguaLHoistFrame AguaLHoistExprFrame AguaLHoistUniverseFrame AguaLAllocationFrame
  AguaLLevelZeroSemantics AguaLPinVectorMeaning AguaCheckerSourceProgram
  AguaLPendingDecode AguaLPendingSyntax AguaLPendingRichQueue AguaLPendingWorker
  AguaLPendingValueCalls AguaLPendingReadbackGrowth AguaLPendingCoreCalls
  AguaLPendingGuardCalls AguaLPendingLevelMemo AguaLPendingGuardFrame AguaLPendingGuardSound.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLArenaHandle
  AguaLArenaNameLevelState AguaLArenaUniverseListPhysical AguaLArenaExprObservation
  AguaLArenaMemoFindFunction AguaLFrontNameMeaning AguaLFrontUtf8Syntax
  AguaLHoistFrame AguaLAllocationFrame AguaLLevelZeroSemantics AguaLPinVectorMeaning
  AguaLPendingDecode AguaLPendingSyntax AguaLPendingRichQueue AguaLPendingWorker
  AguaLPendingValueCalls AguaLPendingReadbackGrowth AguaLPendingCoreCalls
  AguaLPendingGuardCalls AguaLPendingLevelMemo.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardReachable.

Local Opaque AguaCheckerSourceProgram run W U add encode decodeExpr
  CachedExecutable.core UniverseCompare.isEquiv.

Definition Row levels m group entry :=
  exists h e, raw_read levels m group h e /\
    cv_lparams (header entry) = cv_lparams h /\
    decodeExpr (cv_type h) = Some (cv_type (header entry)) /\
    decodeExpr e = Some (body_expr entry).

(** These are precisely the two row premises of Ready.Remaining,
    specialized to theorem groups. *)
Lemma source levels base ds pc entry :
  (exists d raw, nth_error ds (pos pc) = Some d /\ represents levels base (vg pc) raw d) ->
  at_position ds pc entry -> vgKind (vg pc) = Thm ->
  Row levels base (vg pc) entry.
Proof.
  intros (d & raw & At & h & e & rich & value & Read & _ & Body & _ & Params & TypeAt & Form)
    (decl & group & Position & Of & _ & ->) Kind.
  rewrite At in Position. injection Position as Same. subst decl.
  rewrite Kind in Form. cbn [same_form] in Form. destruct Form as [_ ->].
  cbn [from_declaration] in Of. injection Of as Id. subst group.
  exists h,e. exact (conj Read (conj Params (conj TypeAt Body))).
Qed.

Lemma name_frame levels base later m :
  Extends levels base later m ->
  forall h n, FrontNameMeaning base h n -> FrontNameMeaning m h n.
Proof.
  intros (old & new & lists & lists' & graph & graph' & A & B & _ & _ & _ & _ & Views & _).
  exact (fun h n => front_name_meaning_extend old new base m h n
    (state_names _ _ _ A) (state_names _ _ _ B) Views).
Qed.

Lemma row_frame levels base later m group entry :
  Extends levels base later m -> Row levels base group entry ->
  Row later m group entry.
Proof.
  intros Growth (h & e & (Name & Params & TypeAt & Body) & Rest).
  exists h,e. split; [|exact Rest].
  split; [exact (name_frame _ _ _ _ Growth _ _ Name)|]. split.
  - assert (Each : forall values ns, Forall2 (FrontNameMeaning base) values ns ->
          Forall2 (FrontNameMeaning m) values ns).
    { intros values ns Related. induction Related as [|w n values ns Head Tail IH].
      + constructor.
      + constructor; [exact (name_frame _ _ _ _ Growth _ _ Head)|exact IH]. }
    exact (Each _ _ Params).
  - split; [exact (AguaLPendingReadbackGrowth.expression _ _ _ _ _ _ Growth TypeAt)|
            exact (AguaLPendingReadbackGrowth.expression _ _ _ _ _ _ Growth Body)].
Qed.

Definition Observed levels m :=
  exists names lists graph, NameLevelState names levels m /\
    UniverseListsObserved lists m /\ ExprObserved graph m.

Lemma physical levels m group entry :
  Observed levels m -> Row levels m group entry ->
  PhysicalExpr m (type_word group) (cv_type (header entry)) /\
  PhysicalExpr m (value_word group) (body_expr entry).
Proof.
  intros (names & lists & graph & State & _)
    (h & e & (_ & _ & Ty & Value) & _ & DecodeType & DecodeValue).
  split.
  - exists levels,(cv_type h). exact (conj (state_levels _ _ _ State) (conj Ty DecodeType)).
  - exists levels,e. exact (conj (state_levels _ _ _ State) (conj Value DecodeValue)).
Qed.

Section One.
Variable R : mem -> CachedState.CState -> Prop.
Variable fe : SourceIndex.Indexed.
Variable entry : CachedPending.Pending.
Variable group : ValueGroup.
Variables (k : nat) (v g : word).
Local Notation Rel := (Inv R PhysicalExpr entry group).
Local Notation checkedExpr := (body_expr entry).
Local Notation checkedWord := (value_word group).

Definition Cache m x u compared :=
  (forall slot steps,
    memoFindModel schema m x (pinned m) = [W 1;slot;steps] ->
    Positive m x (pinned m) slot -> compared = m -> LevelZero u) /\
  (forall k' slot steps,
    k = Datatypes.S k' -> memoFindModel schema m x (pinned m) = [W 0;slot;steps] ->
    Compared k' x (pinned m) m compared -> AguaLPendingGuardSound.Inputs m x u).

Lemma equivalence m x u compared :
  AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
  Cache m x u compared ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true.
Proof.
  intros (n & slot & steps & Fuel & [Found|Fresh]) [Hit Miss].
  - destruct Found as (Probe & PositiveAt & Same).
    apply (proj2 (UniverseCompare.isEquiv_zero_iff u)).
    exact (proj1 (level_zero_characterization u) (Hit _ _ Probe PositiveAt Same)).
  - destruct Fresh as [Probe Run].
    exact (AguaLPendingGuardSound.computed _ _ _ _ _ (Miss _ _ _ Fuel Probe Run) Run).
Qed.

Definition Start levels loaded off len :=
  Observed levels loaded /\ Row levels loaded group entry /\
  U len = Z.of_nat (List.length (cv_lparams (header entry))) /\
  NamedVector loaded off (cv_lparams (header entry)).

Definition Chain n off len loaded bounded checked validated next :=
  Loose n checkedWord loaded bounded /\ Free n checkedWord bounded checked /\
  Params n off len checkedWord checked validated /\ Constants n v checkedWord validated next.

Definition Predicates :=
  looseBVarsBounded 0 checkedExpr = true /\ hasFvar checkedExpr = false /\
  allLevelParamsDefined (cv_lparams (header entry)) checkedExpr = true /\
  CachedGuards.constsResolveFP (view fe entry) checkedExpr = true.

Definition Path m x u s next :=
  forall n compared off len loaded bounded checked validated later,
    k = Datatypes.S (Datatypes.S n) ->
    AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
    HoistFrame m compared -> AllocationFrame compared loaded ->
    Start later loaded off len ->
    Chain n off len loaded bounded checked validated next ->
    Cache m x u compared /\ Predicates /\ R next s /\ Extends later loaded later next.

Definition Required levels base :=
  forall m s x u next,
    Rel m s -> PhysicalLevel m x u ->
    Guards k v g checkedWord x m next ->
    decVG (erecP m) (Z.to_nat (U g)) = Some group /\
    (exists later, Extends levels base later m) /\ Path m x u s next.

Theorem guard levels base :
  Row levels base group entry -> Required levels base ->
  forall m s x u next,
    Rel m s -> PhysicalLevel m x u ->
    Guards k v g checkedWord x m next ->
    CachedIndexedValues.theoremGuards (view fe entry) (header entry) checkedExpr u =
      BlockInstallation.ret tt /\ Rel next s.
Proof.
  intros Origin Rules m s x u next Before Level Calls.
  destruct (Rules _ _ _ _ _ Before Level Calls) as (Decode & (later & Growth) & Sim).
  destruct (observed _ _ _ _ Growth) as (names & lists & graph & State & Lists & Graph).
  destruct (row_frame _ _ _ _ _ _ Growth Origin)
    as (h & e & Read & ParamsAt & TypeAt & ValueAt).
  destruct (AguaLPendingGuardFrame.parameters _ _ _ _ _ _ _ _ _ _ _ _ _
      Decode State Lists Graph Read Calls) as
    (n & compared & off & len & loaded & bounded & checked & validated & Fuel &
     Trace & Frame & Alloc & Count & NamesAt & Shared & RowAt & Rest).
  pose proof (AguaLHoistFrame.trans _ _ _ Frame (allocation_hoist _ _ Alloc)) as Both.
  assert (Ready : Start later loaded off len).
  { split.
    - exists names,lists,graph. split; [exact Shared|].
      split; [exact (AguaLHoistUniverseFrame.observed _ _ _ Both Lists)|
              exact (AguaLHoistExprFrame.observed _ _ _ Both Graph)].
    - split.
      + exists h,e. exact (conj RowAt (conj ParamsAt (conj TypeAt ValueAt))).
      + rewrite ParamsAt. exact (conj Count NamesAt). }
  destruct (Sim _ _ _ _ _ _ _ _ _ Fuel Trace Frame Alloc Ready Rest)
    as (Memo & (Bounded & FreeOK & Defined & Resolved) & CacheState & Transfer).
  pose proof (equivalence _ _ _ _ Trace Memo) as Equiv.
  split.
  - unfold CachedIndexedValues.theoremGuards, CachedIndexedValues.valueGuards.
    rewrite Equiv, Bounded, FreeOK, Defined, Resolved. reflexivity.
  - split; [exact CacheState|].
    exact (physical _ _ _ _ (observed _ _ _ _ Transfer)
      (row_frame _ _ _ _ _ _ Transfer (proj1 (proj2 Ready)))).
Qed.
End One.

(** The other three simulations are the ones already present in
    CoreCalls.Inner. The source row is supplied by Ready.Remaining. *)
Theorem inner R mode fe entry k v g levels base ds pc :
  (exists d raw, nth_error ds (pos pc) = Some d /\ represents levels base (vg pc) raw d) ->
  at_position ds pc entry ->
  let r := CachedExecutable.core mode (view fe entry) in
  let Rel := Inv R PhysicalExpr entry (vg pc) in
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "infer" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.infer r 0 e s = BlockInstallation.ret (ty,t) /\
       Rel next t /\ PhysicalExpr next (head_word replies) ty) ->
  (forall n m s w e replies next,
     k = Datatypes.S (Datatypes.S n) -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "whnf" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.whnf r 0 e s = BlockInstallation.ret (ty,t) /\
       Rel next t /\ PhysicalExpr next (head_word replies) ty) ->
  (vgKind (vg pc) = Thm -> Required R fe entry (vg pc) k v g levels base) ->
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;type_word (vg pc)] m =
       Ok (replies,next) -> head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)) ->
  Inner R mode fe entry k v g (vg pc).
Proof.
  cbv beta zeta. intros Rows Position Infer Whnf Rules Equal.
  unfold Inner. cbv beta zeta. split; [exact Infer|]. split; [exact Whnf|]. split; [|exact Equal].
  intros m s x u next Kind.
  exact (guard R fe entry (vg pc) k v g levels base (source _ _ _ _ _ Rows Position Kind)
    (Rules Kind) m s x u next).
Qed.
End AguaLPendingGuardReachable.
Print Assumptions AguaLPendingGuardReachable.source.
Print Assumptions AguaLPendingGuardReachable.row_frame.
Print Assumptions AguaLPendingGuardReachable.guard.
Print Assumptions AguaLPendingGuardReachable.inner.
