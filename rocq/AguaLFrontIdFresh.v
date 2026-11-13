(** Actual duplicate-ID check. Success is a physically successful sparse
    miss outside the dense prefix, and leaves the caller state unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLFrontIdGet.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdFresh.
Definition frontIdFreshBody counter findName :=
  Seq (Ite (Compare Ult (Var 0) (Ld64 1 (Const counter))) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Eq (Var 0) (Const tombstone)) (Stop (Const (W 0))) Skip)
  (Seq (Call [1%nat;2%nat;3%nat] findName [Var 0;Const (W 0)])
  (Seq (Ite (Compare Ne (Var 1) (Const (W 0))) (Stop (Const (W 0))) Skip) (Return [Const (W 0)])))).
Definition exactFrontIdFresh counter findName := FunDecl 1 4 (frontIdFreshBody counter findName).
Local Opaque U W add mul eqb.
Theorem front_id_fresh_body p fuel counter schema findName s r final :
  lookup p findName=Some (exactMemoFind schema) ->
  step p (exec p fuel) (frontIdFreshBody counter findName) s=Ok(r,final) ->
  r=Returned [W 0] /\ heap final=heap s /\
  U (readWord (heap s) (tier0 1) counter)<=U (locals s 0) /\ locals s 0<>tombstone /\
  exists slot steps,memoFindModel schema (heap s) (locals s 0) (W 0)=[W 0;slot;steps].
Proof.
  intros Lookup Run;unfold frontIdFreshBody in Run;cbn [step evalArgs evalC evalE evalCmp bind] in Run.
  destruct (ld64 (heap s) (tier0 1) counter) as [size|error] eqn:Size;cbn [bind] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Size) as Count.
  destruct (U (locals s 0) <? U size) eqn:Outside;cbn [bind] in Run;[discriminate|].
  destruct (eqb (locals s 0) tombstone) eqn:Allowed;cbn [bind] in Run;[discriminate|].
  destruct (invoke p (exec p fuel) findName [locals s 0;W 0] s) as [[found after]|error] eqn:Find;
    cbn [bind] in Run;[|discriminate].
  destruct (memo_find_invoke p findName schema fuel s (locals s 0) (W 0) found after Lookup Find)
    as [Model [State Nonempty]];subst after.
  pose proof (memo_probe_outcome (words (heap s) (tier0 (memoArray schema))) (locals s 0) (W 0)
    (memoStamp schema (heap s)) (memoBase schema (heap s)) (memoCount schema (heap s))
    (memoHome (locals s 0) (W 0) (memoCount schema (heap s))) (W 0)) as Outcome.
  fold (memoFindModel schema (heap s) (locals s 0) (W 0)) in Outcome;rewrite <-Model in Outcome.
  destruct Outcome as [Empty|[slot [steps [Miss|Hit]]]];[contradiction| |].
  - rewrite Miss in Run,Model;cbn [setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind] in Run.
    rewrite X64Words.eqb_refl in Run;cbn [negb bind] in Run.
    injection Run as Signal Output;subst r final;split;[reflexivity|split;[reflexivity|]].
    split;[rewrite Count;apply Z.ltb_ge;exact Outside|split;[apply eqb_false;exact Allowed|]].
    exists slot,steps;symmetry;exact Model.
  - rewrite Hit in Run;cbn [setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind] in Run.
    change (eqb (W 1) (W 0)) with false in Run;cbn [negb bind] in Run;discriminate.
Qed.
Theorem front_id_fresh_invoke p fuel name counter schema findName s i values final :
  lookup p name=Some (exactFrontIdFresh counter findName) -> lookup p findName=Some (exactMemoFind schema) ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) ->
  values=[W 0] /\ final=s /\ U (readWord (heap s) (tier0 1) counter)<=U i /\ i<>tombstone /\
  exists slot steps,memoFindModel schema (heap s) i (W 0)=[W 0;slot;steps].
Proof.
  intros Fresh Find Run;apply invoke_body with (fd:=exactFrontIdFresh counter findName) in Run;[|exact Fresh].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdFreshBody counter findName) (State (heap s) (localsInit [i]))=Ok(r,last)) in Body.
  destruct (front_id_fresh_body p fuel counter schema findName (State (heap s) (localsInit [i])) r last Find Body)
    as [Signal [Memory Rest]].
  subst r;split;[exact Values|split;[rewrite Memory in Output;destruct s;exact Output|exact Rest]].
Qed.
Print Assumptions front_id_fresh_invoke.
End AguaLFrontIdFresh.
