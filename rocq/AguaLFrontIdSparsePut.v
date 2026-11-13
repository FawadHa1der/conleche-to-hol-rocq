(** Exact sparse overwrite arm of the staged ID setter. The dense append
    guard remains explicit, including a full dense array at its frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoPutHit AguaLArenaMemoValueWrite
  AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparseRelation AguaLFrontSparsePresent.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoPutHit AguaLArenaMemoValueWrite
  AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparseRelation AguaLFrontSparsePresent.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdSparsePut.
Definition FrontSparsePath m array counter i :=
  U (readWord m (tier0 1) counter)<=U i /\
  (i<>readWord m (tier0 1) counter \/ U (len64 m (tier0 array))<=U (evalBin BShr i (W 1))).
Local Opaque U W evalBin add mul eqb.
Theorem front_id_put_sparse_body p fuel array counter schema findName putName grow s r final sparse prior :
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  FrontSparsePath (heap s) array counter (locals s 0) -> FrontSparseRelation schema (heap s) sparse ->
  sparse (locals s 0)=Some prior ->
  step p (exec p fuel) (frontIdPutBody array counter findName putName) s=Ok(r,final) ->
  r=Returned [W 0] /\ locals s 0<>tombstone /\ exists slot steps,
    memoFindModel schema (heap s) (locals s 0) (W 0)=[W 1;slot;steps] /\
    heap final=memoSetValue schema (heap s) slot (locals s 1) /\
    bound (add (mul slot (W 4)) (W 3)) (words (heap s) (tier0 (memoArray schema)))=true.
Proof.
  intros FindLookup PutLookup [Outside NoAppend] Relation Present Run.
  unfold frontIdPutBody in Run;cbn [step evalC evalArgs evalE evalCmp bind] in Run.
  destruct (ld64 (heap s) (tier0 1) counter) as [size|error] eqn:Size;cbn [bind setLoc locals Nat.eqb heap] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Size) as Count.
  cbn [setLoc locals heap Nat.eqb evalCmp] in Run.
  assert (SkipAppend: (if eqb (locals s 0) size then
    U (evalBin BShr (locals s 0) (W 1)) <? U (len64 (heap s) (tier0 array)) else false)=false).
  { destruct (eqb (locals s 0) size) eqn:Equal;[|reflexivity].
    apply eqb_spec in Equal;destruct NoAppend as [Different|Full];[exfalso;apply Different;rewrite Count;exact Equal|].
    apply Z.ltb_ge;exact Full. }
  destruct (eqb (locals s 0) size) eqn:Equal;cbn [bind setLoc locals Nat.eqb heap] in Run;[rewrite SkipAppend in Run|];cbn [bind setLoc locals Nat.eqb heap] in Run.
  all: assert (Beyond:(U (locals s 0) <? U size)=false) by (apply Z.ltb_ge;rewrite <-Count;exact Outside).
  all: rewrite Beyond in Run;cbn [bind setLoc locals Nat.eqb heap] in Run.
  all: destruct (eqb (locals s 0) (W 18446744073709551615)) eqn:NotTomb;cbn [bind setLoc locals Nat.eqb heap] in Run;[discriminate|].
  all: destruct (invoke p (exec p fuel) findName [locals s 0;W 0] (setLoc s 2 size)) as [[found after]|error] eqn:Find;
    cbn [bind setLoc locals Nat.eqb heap] in Run;[|discriminate].
  all: destruct (memo_find_invoke p findName schema fuel (setLoc s 2 size) (locals s 0) (W 0) found after FindLookup Find)
    as [Model [State Nonempty]];subst after;cbn [heap setLoc] in Model.
  all: assert (Allowed:locals s 0<>tombstone) by (apply eqb_false;exact NotTomb).
  all: destruct (front_sparse_present schema (heap s) sparse (locals s 0) prior Relation Allowed Present
    ltac:(rewrite <-Model;exact Nonempty)) as [slot [steps Hit]].
  all: rewrite <-Model in Hit;rewrite Hit in Run;
    cbn [evalArgs evalE setLocs setLoc locals Nat.eqb hd tl heap bind] in Run.
  all: destruct (invoke p (exec p fuel) putName [locals s 0;W 0;locals s 1;W 1;slot]
    (setLoc (setLoc (setLoc (setLoc s 2 size) 3 (W 1)) 4 slot) 5 steps)) as [[out after]|error] eqn:Put;
    cbn [bind setLoc locals Nat.eqb heap] in Run;[|discriminate].
  all: destruct (memo_put_hit_invoke p fuel putName schema grow
    (setLoc (setLoc (setLoc (setLoc s 2 size) 3 (W 1)) 4 slot) 5 steps)
    (locals s 0) (W 0) (locals s 1) (W 1) slot out after PutLookup ltac:(discriminate) Put)
    as [Values [Locals [Memory Bound]]].
  all: injection Run as Signal Output;subst r final;split;[reflexivity|split;[exact Allowed|exists slot,steps]].
  all: split;[rewrite <-Model;exact Hit|split;[exact Memory|exact Bound]].
Qed.
Theorem front_id_put_sparse_invoke p fuel name array counter schema findName putName grow s i value values final sparse prior :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  FrontSparsePath (heap s) array counter i -> FrontSparseRelation schema (heap s) sparse -> sparse i=Some prior ->
  invoke p (exec p fuel) name [i;value] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\ i<>tombstone /\ exists slot steps,
    memoFindModel schema (heap s) i (W 0)=[W 1;slot;steps] /\
    heap final=memoSetValue schema (heap s) slot value /\
    bound (add (mul slot (W 4)) (W 3)) (words (heap s) (tier0 (memoArray schema)))=true.
Proof.
  intros Lookup Find Put Path Relation Present Run.
  apply invoke_body with (fd:=exactFrontIdPut array counter findName putName) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdPutBody array counter findName putName)
    (State (heap s) (localsInit [i;value]))=Ok(r,last)) in Body.
  destruct (front_id_put_sparse_body p fuel array counter schema findName putName grow
    (State (heap s) (localsInit [i;value])) r last sparse prior Find Put Path Relation Present Body)
    as [Signal [Allowed [slot [steps [Hit [Memory Bound]]]]]].
  subst r final;split;[exact Values|split;[reflexivity|split;[exact Allowed|]]].
  exists slot,steps;exact (conj Hit (conj Memory Bound)).
Qed.
Print Assumptions front_id_put_sparse_body.
Print Assumptions front_id_put_sparse_invoke.
End AguaLFrontIdSparsePut.
