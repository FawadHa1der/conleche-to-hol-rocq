(** The theorem branch of the cached worker. Instantiating the guard
    contract now requires a stamped-entry invariant, support for the
    actual open-scratch comparison fallback, and the four traversal
    simulations at their real arguments and cache epochs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare BlockInstall SourceIndex CachedPending CachedState CachedCoreCalls
  CachedExecutable CachedIndexedValues CachedGuards X64Words AguaL AguaLEnvRec
  AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaMemoFindFunction AguaLArenaLevelGraph
  AguaLArenaLevelDenotation AguaLArenaLevelSyntax AguaLFrontLevelMeaning
  AguaLTemporaryLevelReset AguaLLevelZeroSemantics AguaLLevelEquivZeroContract
  AguaCheckerLevelLeqZero AguaCheckerSourceProgram AguaLPendingOpenLevel
  AguaLPendingLevelMemo AguaLPendingGuardCalls AguaLPendingValueCalls
  AguaLPendingWorker AguaLPendingCoreCalls.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLArenaNameGraph
  AguaLArenaNameLevelState AguaLArenaMemoFindFunction AguaLArenaLevelGraph AguaLArenaLevelDenotation
  AguaLArenaLevelSyntax AguaLFrontLevelMeaning AguaLTemporaryLevelReset
  AguaLLevelZeroSemantics AguaLLevelEquivZeroContract AguaLPendingOpenLevel
  AguaLPendingLevelMemo AguaLPendingGuardCalls AguaLPendingValueCalls
  AguaLPendingWorker AguaLPendingCoreCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardSound.

Local Opaque AguaCheckerSourceProgram W U add invoke run levelView
  CachedExecutable.core UniverseCompare.isEquiv.

(** A closed name tier already has a complete comparison proof. Only
    the open case remains in the conditional result below. *)
Lemma closed names levels m u :
  nameScratchOpen names = false -> ~ Fallback names levels m u.
Proof.
  intros Closed [Nonzero (fuel & x & z & s & replies & after &
    _ & State & Read & Zero & Call & Answer)].
  destruct (checker_level_leq_contract fuel names levels s (W 10000) x z
    (Syntax.Level_simplify u) replies after State Closed Read Zero Call)
    as (_ & reply & Replies & Sound).
  subst replies. exact (simplified_nonzero_not_zero u Nonzero (Sound Answer)).
Qed.

Lemma pinned_zero levels m d :
  levelView levels (pinned m) = Some (NodeZero,d) ->
  FrontLevelMeaning levels m (pinned m) Syntax.LZero.
Proof.
  intro Node. exists 0,1. unfold denoteSyntaxLevel. cbn [denoteLevel].
  rewrite Node. reflexivity.
Qed.

Definition Inputs m x u :=
  exists names levels d,
    NameLevelState names levels m /\
    FrontLevelMeaning levels m x u /\
    levelView levels (pinned m) = Some (NodeZero,d) /\
    (nameScratchOpen names = true -> ~ Fallback names levels (temporaryLevelReset m) u).

Lemma computed k x m t u :
  Inputs m x u -> Compared k x (pinned m) m t ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true.
Proof.
  intros (names & levels & d & State & Input & Zero & Open)
    (n & answers & compared & slots & writes & _ & Call & Answer & _).
  destruct (reset_compare _ _ _ _ _ _ _ _ _ State Input (pinned_zero _ _ _ Zero) Call Answer)
    as [Yes|Other]; [exact Yes|].
  destruct (nameScratchOpen names) eqn:Flag.
  - exfalso. apply Open; [reflexivity|exact Other].
  - exact (False_rect _ (closed _ _ _ _ Flag Other)).
Qed.

Section TheoremGuard.
Variables (R : mem -> CachedState.CState -> Prop).
Variable fe : SourceIndex.Indexed.
Variable entry : CachedPending.Pending.
Variable group : ValueGroup.
Variables (k : nat) (v g : word).
Local Notation Rel := (Inv R PhysicalExpr entry group).
Local Notation pendingExpr := (body_expr entry).
Local Notation pendingWord := (value_word group).

(** On the hit path the finder has already proved both keys, the live
    stamp and the positive result. On the miss path only the real
    lvl_eq execution and its subsequent memo update must be handled. *)
Definition Memo :=
  (forall m s x u slot steps,
    Rel m s -> PhysicalLevel m x u ->
    memoFindModel schema m x (pinned m) = [W 1;slot;steps] ->
    Positive m x (pinned m) slot -> LevelZero u) /\
  (forall n m s x u t slot steps,
    k = Datatypes.S n -> Rel m s -> PhysicalLevel m x u ->
    memoFindModel schema m x (pinned m) = [W 0;slot;steps] ->
    Compared n x (pinned m) m t -> Inputs m x u /\ Rel t s).

Lemma comparison m s x u next :
  Memo -> Rel m s -> PhysicalLevel m x u ->
  AguaLPendingLevelMemo.Trace k x (pinned m) m next ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true /\ Rel next s.
Proof.
  intros [Hit Miss] Before Read (n & slot & steps & Fuel & [Found|Fresh]).
  - destruct Found as (Probe & PositiveSlot & ->). split; [|exact Before].
    apply (proj2 (UniverseCompare.isEquiv_zero_iff u)).
    exact (proj1 (level_zero_characterization u) (Hit _ _ _ _ _ _ Before Read Probe PositiveSlot)).
  - destruct Fresh as [Probe Recompute].
    destruct (Miss _ _ _ _ _ _ _ _ Fuel Before Read Probe Recompute) as [Ready After].
    exact (conj (computed _ _ _ _ _ Ready Recompute) After).
Qed.

(** [At] can carry the physical name slice, the visibility, the
    expression readback and any traversal cache invariants. Its
    witnesses at adjacent calls use the exact same heap and CState. *)
Definition Traversals :=
  forall n, k = Datatypes.S (Datatypes.S n) ->
  exists At : nat -> word -> word -> mem -> CachedState.CState -> Prop,
    (forall m s off len t,
      Rel m s -> Slice n (add g (W 1)) m off len t -> At 0 off len t s) /\
    (forall off len m s t,
      At 0 off len m s -> Loose n pendingWord m t ->
      looseBVarsBounded 0 pendingExpr = true /\ At 1 off len t s) /\
    (forall off len m s t,
      At 1 off len m s -> Free n pendingWord m t ->
      hasFvar pendingExpr = false /\ At 2 off len t s) /\
    (forall off len m s t,
      At 2 off len m s -> Params n off len pendingWord m t ->
      allLevelParamsDefined (cv_lparams (header entry)) pendingExpr = true /\ At 3 off len t s) /\
    (forall off len m s t,
      At 3 off len m s -> Constants n v pendingWord m t ->
      CachedGuards.constsResolveFP (view fe entry) pendingExpr = true /\ Rel t s).

Definition Services := vgKind group = Thm -> Memo /\ Traversals.

Theorem check m s x u next :
  Services -> vgKind group = Thm -> Rel m s -> PhysicalLevel m x u ->
  Guards k v g pendingWord x m next ->
  CachedIndexedValues.theoremGuards (view fe entry) (header entry) pendingExpr u =
    BlockInstallation.ret tt /\ Rel next s.
Proof.
  intros Rules Kind Before Level
    (pins & ready & replies & compared & checked & Pin & Equal & Two & Install).
  destruct (Rules Kind) as [Cache Stages].
  destruct (AguaLPendingLevelMemo.pin _ _ _ _ Pin) as (Same & Values & _).
  subst ready pins.
  destruct (comparison _ _ _ _ _ Cache Before Level
    (AguaLPendingLevelMemo.answer _ _ _ _ _ _ Equal Two)) as [Equiv Related].
  destruct (AguaLPendingGuardCalls.install _ _ _ _ _ _ _ Install)
    as (_ & n & Fuel & off & len & loaded & bounded & tested & valid &
        Copy & Bound & NoFree & All & Resolved).
  destruct (Stages n Fuel) as (At & Copying & Bounds & FreeVars & Levels & Resolve).
  pose proof (Copying _ _ _ _ _ Related Copy) as Loaded.
  destruct (Bounds _ _ _ _ _ Loaded Bound) as [LooseOK Bounded].
  destruct (FreeVars _ _ _ _ _ Bounded NoFree) as [FreeOK Tested].
  destruct (Levels _ _ _ _ _ Tested All) as [ParamsOK Declared].
  destruct (Resolve _ _ _ _ _ Declared Resolved) as [ConstsOK After].
  split; [|exact After].
  unfold CachedIndexedValues.theoremGuards, CachedIndexedValues.valueGuards.
  rewrite Equiv, LooseOK, FreeOK, ParamsOK, ConstsOK. reflexivity.
Qed.

Theorem inner mode :
  let r := CachedExecutable.core mode (view fe entry) in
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
  Services ->
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;type_word group] m =
       Ok (replies,next) -> head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)) ->
  Inner R mode fe entry k v g group.
Proof.
  cbv beta zeta. intros Infer Whnf Rules Equal.
  unfold Inner. cbv beta zeta.
  split; [exact Infer|]. split; [exact Whnf|]. split; [|exact Equal].
  intros m s x u next. exact (check m s x u next Rules).
Qed.
End TheoremGuard.
End AguaLPendingGuardSound.
Print Assumptions AguaLPendingGuardSound.closed.
Print Assumptions AguaLPendingGuardSound.computed.
Print Assumptions AguaLPendingGuardSound.check.
Print Assumptions AguaLPendingGuardSound.inner.
