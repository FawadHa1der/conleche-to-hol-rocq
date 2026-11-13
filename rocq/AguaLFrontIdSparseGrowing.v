(** Exact fresh sparse ID setter dispatch, now including the complete real
    growth branch and its proved logical and physical effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoFreshMemory AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
  AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparseRelation AguaLFrontSparseAbsent AguaLFrontIdSparsePut
  AguaLFrontTableOverwrite AguaLFrontMemoPutInvoke.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoFreshMemory AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
  AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparseRelation AguaLFrontSparseAbsent AguaLFrontIdSparsePut
  AguaLFrontTableOverwrite AguaLFrontMemoPutInvoke.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdSparseGrowing.
Local Opaque U W evalBin add mul eqb.
Theorem front_id_put_sparse_growing_body p fuel array counter schema findName putName s r final sparse :
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  memoArray schema<>1%nat -> FrontSparsePath (heap s) array counter (locals s 0) ->
  FrontSparseRelation schema (heap s) sparse -> sparse (locals s 0)=None -> U (locals s 1)<4294967296 ->
  step p (exec p fuel) (frontIdPutBody array counter findName putName) s=Ok(r,final) ->
  r=Returned [W 0] /\ FrontSparseRelation schema (heap final) (bindFront sparse (locals s 0) (locals s 1)) /\
  exists before slot count,heap final=memoFreshMemory schema before slot (memoStamp schema before) (locals s 0) (W 0) (locals s 1) count /\
    (before=heap s \/ exists moved,memoGrowAt schema (memoStamp schema (heap s))
      (memoBase schema (heap s)) (memoCount schema (heap s)) (heap s)=Some(before,moved)).
Proof.
  intros FindLookup PutLookup Ctl [Outside NoAppend] Relation Absent Fits Run.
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
  all: destruct (front_sparse_absent schema (heap s) sparse (locals s 0) Relation Allowed Absent
    ltac:(rewrite <-Model;exact Nonempty)) as [slot [steps Hit]].
  all: rewrite <-Model in Hit;rewrite Hit in Run;
    cbn [evalArgs evalE setLocs setLoc locals Nat.eqb hd tl heap bind] in Run.
  all: destruct (invoke p (exec p fuel) putName [locals s 0;W 0;locals s 1;W 0;slot]
    (setLoc (setLoc (setLoc (setLoc s 2 size) 3 (W 0)) 4 slot) 5 steps)) as [[out after]|error] eqn:Put;
    cbn [bind setLoc locals Nat.eqb heap] in Run;[|discriminate].
  all: destruct (front_memo_put_fresh_invoke p fuel putName schema
    (setLoc (setLoc (setLoc (setLoc s 2 size) 3 (W 0)) 4 slot) 5 steps)
    (locals s 0) (locals s 1) slot steps out after sparse PutLookup Ctl Relation Allowed Fits
    ltac:(cbn [heap setLoc];rewrite <-Model;exact Hit) Put) as [Values [Locals [Result Memory]]].
  all: injection Run as Signal Output;subst r final;split;[reflexivity|split;[exact Result|exact Memory]].
Qed.
Theorem front_id_put_sparse_growing_invoke p fuel name array counter schema findName putName s i value values final sparse :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  memoArray schema<>1%nat -> FrontSparsePath (heap s) array counter i ->
  FrontSparseRelation schema (heap s) sparse -> sparse i=None -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\ FrontSparseRelation schema (heap final) (bindFront sparse i value) /\
  exists before slot count,heap final=memoFreshMemory schema before slot (memoStamp schema before) i (W 0) value count /\
    (before=heap s \/ exists moved,memoGrowAt schema (memoStamp schema (heap s))
      (memoBase schema (heap s)) (memoCount schema (heap s)) (heap s)=Some(before,moved)).
Proof.
  intros Lookup Find Put Ctl Path Relation Absent Fits Run.
  apply invoke_body with (fd:=exactFrontIdPut array counter findName putName) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdPutBody array counter findName putName)
    (State (heap s) (localsInit [i;value]))=Ok(r,last)) in Body.
  destruct (front_id_put_sparse_growing_body p fuel array counter schema findName putName
    (State (heap s) (localsInit [i;value])) r last sparse Find Put Ctl Path Relation Absent Fits Body) as [Signal [Result Memory]].
  subst r final;exact (conj Values (conj eq_refl (conj Result Memory))).
Qed.
Print Assumptions front_id_put_sparse_growing_invoke.
End AguaLFrontIdSparseGrowing.
