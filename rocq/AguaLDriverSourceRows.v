(** The original L phase A either signals an error, returns the
    distinguished word one, or reaches preparation with the same user
    state as the source byte and Fast parsers. The latter alternative
    also covers every handoff to phase B, including phase B errors. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportFastDriver SourcePreludeParse
  SourceHoistDecodedIndex X64Words AguaL AguaLModeDispatch AguaLAbiLayout
  AguaLAbiInitialHeap AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLRomNamesPins
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaCheckerReservedNameValues AguaCheckerTable AguaCheckerSourceProgram AguaCheckerEntryAfterFrontend
  AguaCheckerModeCode AguaCheckerCallExecution AguaCheckerCompleteDriverExecution
  AguaLDriverSource AguaLDriverPhases AguaLDriverPreparedPins.
Import ListNotations X64Words AguaL AguaLModeDispatch AguaLAbiLayout
  AguaLAbiInitialHeap AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLRomNamesPins
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  SourceHoistDecodedIndex AguaLDriverSource AguaLDriverPhases AguaLDriverPreparedPins.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverSourceRows.

Local Opaque AguaCheckerSourceProgram run exec checkerTable checkerAfterPreparation
  SourcePreludeParse.state abiFuelM checkerDriverFirst checkerDriverSecond.

(** Index the residual execution by the very heap and return vector
    used for the direct result or passed to the second phase. *)
Definition FrontendRun input values final :=
  exists user, Parsed input user /\
    exists records k signal last start names levels lists graph persistent scratch
      handles nameHandles levelHandles raw declarations,
    AllFileInputLines (octets input) 0 records /\
    applyAllFileLines StateD_init records = inr user /\
    abiFuelM = Datatypes.S k /\ values = retVal signal /\ final = heap last /\
    Related declarations (preparedDecls user) /\
    TenSourceState names levels lists graph persistent scratch (heap start)
      handles nameHandles levelHandles raw /\
    ParamReady (heap start) /\ FullDeclarationArena levels (heap start) declarations /\
    SourceRows user levels (heap start) declarations /\
    readWord (heap start) (tier0 1) (W 1) = W 0 /\
    NamesPinned (heap start) (W 1) checkerReservedPrimaryNames /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation (setLocs start [2%nat] [W 0]) = Ok (signal,last).

Theorem prepared_frontend input pins vs m :
  Z.of_nat (List.length input) < halfModulus ->
  phaseA input pins = Ok (vs,m) ->
  hd (W 0) vs <> W 1 ->
  PreparedFirst input pins [hd (W 0) vs] m /\ FrontendRun input vs m.
Proof.
  intros Small Phase Active.
  assert (First : checkerDriverFirst input pins = Ok ([hd (W 0) vs],m)).
  { rewrite first_dispatch, Phase. reflexivity. }
  pose proof (driver_first_prepared _ _ _ _ Small First Active) as Prep.
  split; [exact Prep|].
  destruct Prep as [_ [_ (returned & _ & _ & Run & records & k & signal & last &
    start & names & levels & lists & graph & persistent & scratch & handles & nh &
    lh & raw & user & ds & Lines & Fuel & Values & Heap & Applied & Decode &
    StateOK & Room & Arena & Clear & Pinned & Rest)]].
  change (phaseA input pins = Ok (returned,m)) in Run.
  rewrite Phase in Run. assert (Same : vs = returned) by (injection Run; trivial).
  rewrite <- Same in Values.
  rewrite initial_octets in Lines.
  exists user. split.
  - assert (Fit : Z.of_nat (List.length input) < wordModulus).
    { unfold halfModulus in Small. unfold wordModulus. lia. }
    exact (fast _ _ _ Fit Lines Applied).
  - exists records,k,signal,last,start,names,levels,lists,graph,persistent,scratch,handles,nh,lh,raw,ds.
    split; [exact Lines|]. split; [exact Applied|]. split; [exact Fuel|].
    split; [exact Values|]. split; [exact Heap|]. split; [exact Decode|].
    split; [exact StateOK|]. split; [exact Room|]. split; [exact Arena|].
    split; [exact (source_rows user levels (heap start) ds Decode Arena)|].
    exact (conj Clear (conj Pinned Rest)).
Qed.

Local Opaque phaseA phaseB.
Definition SourcePath input pins (r : AguaL.result (list word * AguaL.mem)) :=
  (exists e, phaseA input pins = Error e /\ r = Error e) \/
  (exists vs m, phaseA input pins = Ok (vs,m) /\ hd (W 0) vs = W 1 /\ r = Ok (vs,m)) \/
  (exists vs m, phaseA input pins = Ok (vs,m) /\
    hd (W 0) vs <> W 1 /\
    PreparedFirst input pins [hd (W 0) vs] m /\ FrontendRun input vs m /\
    ((U (hd (W 0) vs) < halfModulus /\ r = Ok (vs,m)) \/
     (halfModulus <= U (hd (W 0) vs) /\
      r = phaseB (sub (hd (W 0) vs) (W halfModulus)) m))).

Theorem source_path input pins :
  Z.of_nat (List.length input) < halfModulus ->
  SourcePath input pins (phases input pins).
Proof.
  intro Small. unfold phases.
  destruct (phaseA input pins) as [[vs m]|e] eqn:Phase.
  - right. destruct (X64Words.eqb (hd (W 0) vs) (W 1)) eqn:One.
    + apply X64Words.eqb_spec in One. left. exists vs,m.
      split; [exact Phase|]. split; [exact One|].
      cbn [DriverResult]. rewrite One. reflexivity.
    + apply X64Words.eqb_false in One. right. exists vs,m.
      destruct (prepared_frontend _ _ _ _ Small Phase One) as [Prep Front].
      split; [exact Phase|]. split; [exact One|]. split; [exact Prep|]. split; [exact Front|].
      cbn [DriverResult].
      destruct (Z.ltb (U (hd (W 0) vs)) halfModulus) eqn:Low.
      * left. exact (conj (proj1 (Z.ltb_lt _ _) Low) eq_refl).
      * right. exact (conj (proj1 (Z.ltb_ge _ _) Low) eq_refl).
  - left. exists e. exact (conj Phase eq_refl).
Qed.

End AguaLDriverSourceRows.
Print Assumptions AguaLDriverSourceRows.prepared_frontend.
Print Assumptions AguaLDriverSourceRows.source_path.
