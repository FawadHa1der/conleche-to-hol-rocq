(** The second dense arm of the actual ID putter overwrites a bound ID
    without advancing its prefix. Successful stores establish the lane bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLFrontIdPut.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLFrontIdPut.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdOverwrite.
Local Opaque U W.
Theorem front_id_put_overwrite p k array counter findName putName s r final :
  U (locals s 0)<U (readWord (heap s) (tier0 1) counter) ->
  step p k (frontIdPutBody array counter findName putName) s=Ok(r,final) ->
  r=Returned [W 0] /\ heap final=set32 (heap s) (tier0 array) (locals s 0) (locals s 1) /\
    (U (locals s 0)/2 <? Z.of_nat (List.length (words (heap s) (tier0 array))))=true.
Proof.
  intros Inside Run;cbn [frontIdPutBody frontIdDenseWrite step evalC evalArgs evalE bind setLoc locals Nat.eqb heap setHeap] in Run.
  destruct (ld64 (heap s) (tier0 1) counter) as [size|error] eqn:Size;cbn [bind setLoc locals Nat.eqb evalCmp heap] in Run;[|discriminate].
  pose proof (front_id_ld64 (heap s) (tier0 1) counter size Size) as Count.
  assert (Less:U (locals s 0)<U size) by (rewrite <-Count;exact Inside).
  assert (Different:eqb (locals s 0) size=false) by (apply eqb_false;intro Equal;rewrite Equal in Less;lia).
  assert (Below:(U (locals s 0) <? U size)=true) by (apply Z.ltb_lt;exact Less).
  rewrite Different in Run;cbn [bind evalCmp setLoc locals Nat.eqb heap] in Run.
  rewrite Below in Run;cbn [bind] in Run.
  change (tierA array (W 0)) with (tier0 array) in Run.
  destruct (U (locals s 0)/2 <? Z.of_nat (List.length (words (heap s) (tier0 array)))) eqn:Half;
    cbn [bind heap setHeap locals setLoc Nat.eqb] in Run;[|discriminate].
  injection Run as Signal Output;subst r final;split;[reflexivity|];split;reflexivity.
Qed.
Theorem front_id_put_overwrite_invoke p fuel name array counter findName putName s i value values final :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  U i<U (readWord (heap s) (tier0 1) counter) ->
  invoke p (exec p fuel) name [i;value] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\ heap final=set32 (heap s) (tier0 array) i value /\
    (U i/2 <? Z.of_nat (List.length (words (heap s) (tier0 array))))=true.
Proof.
  intros Lookup Inside Run;apply invoke_body with (fd:=exactFrontIdPut array counter findName putName) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdPutBody array counter findName putName)
    (State (heap s) (localsInit [i;value]))=Ok(r,last)) in Body.
  destruct (front_id_put_overwrite p (exec p fuel) array counter findName putName
    (State (heap s) (localsInit [i;value])) r last Inside Body) as [Signal [Memory Bound]].
  subst r final;cbn [retVal] in Values;split;[exact Values|];split;[reflexivity|exact (conj Memory Bound)].
Qed.
Print Assumptions front_id_put_overwrite_invoke.
End AguaLFrontIdOverwrite.
