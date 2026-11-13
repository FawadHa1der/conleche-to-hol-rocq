(** Exact dense/sparse ID insertion. The dense frontier arm writes the real
    packed lane and advances the precise CTL prefix counter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontDense AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontDense AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdPut.
Definition frontIdDenseWrite array := St32T array (Const (W 0)) (Var 0) (Var 1).
Definition frontIdPutBody array counter findName putName :=
  Seq (Assign 2 (Ld64 1 (Const counter)))
  (Seq (Ite (CAnd (Compare Eq (Var 0) (Var 2))
    (Compare Ult (Binary BShr (Var 0) (Const (W 1))) (Len64 array)))
    (Seq (frontIdDenseWrite array) (Seq (St64 1 (Const counter) (Binary BAdd (Var 0) (Const (W 1)))) (Return [Const (W 0)]))) Skip)
  (Seq (Ite (Compare Ult (Var 0) (Var 2)) (Seq (frontIdDenseWrite array) (Return [Const (W 0)])) Skip)
  (Seq (Ite (Compare Eq (Var 0) (Const (W 18446744073709551615))) (Stop (Const (W 0))) Skip)
  (Seq (Call [3%nat;4%nat;5%nat] findName [Var 0;Const (W 0)])
  (Seq (Call [6%nat] putName [Var 0;Const (W 0);Var 1;Var 3;Var 4]) (Return [Const (W 0)])))))).
Definition exactFrontIdPut array counter findName putName := FunDecl 2 7 (frontIdPutBody array counter findName putName).
Definition frontIdAppend m array counter i value := set64 (set32 m (tier0 array) i value) (tier0 1) counter (add i (W 1)).
Local Opaque U W.
Theorem front_id_put_append p k array counter findName putName s r final :
  locals s 0=readWord (heap s) (tier0 1) counter ->
  U (evalBin BShr (locals s 0) (W 1))<U (len64 (heap s) (tier0 array)) ->
  step p k (frontIdPutBody array counter findName putName) s=Ok(r,final) ->
  r=Returned [W 0] /\ heap final=frontIdAppend (heap s) array counter (locals s 0) (locals s 1) /\
    (U (locals s 0)/2 <? Z.of_nat (List.length (words (heap s) (tier0 array))))=true /\
    bound counter (words (set32 (heap s) (tier0 array) (locals s 0) (locals s 1)) (tier0 1))=true.
Proof.
  intros Frontier Room Run;cbn [frontIdPutBody frontIdDenseWrite step evalC evalArgs evalE bind setLoc locals Nat.eqb heap setHeap] in Run.
  destruct (ld64 (heap s) (tier0 1) counter) as [size|error] eqn:Size;cbn [bind setLoc locals Nat.eqb evalCmp heap] in Run;[|discriminate].
  pose proof (front_id_ld64 (heap s) (tier0 1) counter size Size) as Count.
  assert (Equal:eqb (locals s 0) size=true) by (apply eqb_spec;rewrite Frontier;exact Count).
  assert (Fits:(U (evalBin BShr (locals s 0) (W 1)) <? U (len64 (heap s) (tier0 array)))=true) by (apply Z.ltb_lt;exact Room).
  rewrite Equal,Fits in Run;cbn [bind] in Run.
  change (tierA array (W 0)) with (tier0 array) in Run.
  destruct (U (locals s 0)/2 <? Z.of_nat (List.length (words (heap s) (tier0 array)))) eqn:Half;cbn [bind heap setHeap locals setLoc Nat.eqb] in Run;[|discriminate].
  destruct (bound counter (words (set32 (heap s) (tier0 array) (locals s 0) (locals s 1)) (tier0 1))) eqn:Ctl;
    cbn [bind] in Run;[|discriminate].
  injection Run as Signal Output;subst r final;split;[reflexivity|];split;[reflexivity|split;reflexivity].
Qed.
Theorem front_id_put_append_invoke p fuel name array counter findName putName s i value values final :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  i=readWord (heap s) (tier0 1) counter ->
  U (evalBin BShr i (W 1))<U (len64 (heap s) (tier0 array)) ->
  invoke p (exec p fuel) name [i;value] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\ heap final=frontIdAppend (heap s) array counter i value /\
    (U i/2 <? Z.of_nat (List.length (words (heap s) (tier0 array))))=true /\
    bound counter (words (set32 (heap s) (tier0 array) i value) (tier0 1))=true.
Proof.
  intros Lookup Frontier Room Run;apply invoke_body with (fd:=exactFrontIdPut array counter findName putName) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdPutBody array counter findName putName)
    (State (heap s) (localsInit [i;value]))=Ok(r,last)) in Body.
  destruct (front_id_put_append p (exec p fuel) array counter findName putName
    (State (heap s) (localsInit [i;value])) r last Frontier Room Body) as [Signal [Memory Bounds]].
  subst r final;cbn [retVal] in Values;split;[exact Values|];split;[reflexivity|exact (conj Memory Bounds)].
Qed.
Print Assumptions front_id_put_append_invoke.
Print Assumptions front_id_put_append.
End AguaLFrontIdPut.
