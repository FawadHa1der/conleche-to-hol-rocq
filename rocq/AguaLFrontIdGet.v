(** Exact dense/sparse ID getter. Its dense success branch returns the actual
    packed lane, with no call to the sparse finder and no memory change. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontDense.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontDense.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdGet.
Definition frontIdGetBody array counter sparse findName :=
  Seq (Ite (Compare Ult (Var 0) (Ld64 1 (Const counter)))
    (Return [Ld32T array (Const (W 0)) (Var 0)]) Skip)
  (Seq (Ite (Compare Eq (Var 0) (Const (W 18446744073709551615))) (Stop (Const (W 0))) Skip)
  (Seq (Call [1%nat;2%nat;3%nat] findName [Var 0;Const (W 0)])
  (Seq (Ite (Compare Eq (Var 1) (Const (W 0))) (Stop (Const (W 0))) Skip)
    (Return [Ld64 sparse (Binary BAdd (Binary BMul (Var 2) (Const (W 4))) (Const (W 3)))])))).
Definition exactFrontIdGet array counter sparse findName := FunDecl 1 4 (frontIdGetBody array counter sparse findName).
Local Opaque U W.
Lemma front_id_ld64 m a i v : ld64 m a i=Ok v -> readWord m a i=v.
Proof.
  unfold ld64,readWord,getD;destruct (getZ (words m a) (U i));cbn [checked];intro E;[injection E as V;exact V|discriminate].
Qed.
Theorem front_id_get_dense p k array counter sparse findName s r final :
  U (locals s 0)<U (readWord (heap s) (tier0 1) counter) ->
  step p k (frontIdGetBody array counter sparse findName) s=Ok(r,final) ->
  r=Returned [frontDenseRead (heap s) array (locals s 0)] /\ final=s.
Proof.
  intros Inside Run;cbn [frontIdGetBody step evalC evalArgs evalE bind] in Run.
  destruct (ld64 (heap s) (tier0 1) counter) as [size|error] eqn:Size;cbn [bind evalCmp] in Run;[|discriminate].
  pose proof (front_id_ld64 (heap s) (tier0 1) counter size Size) as Count.
  assert (Bound:(U (locals s 0) <? U size)=true) by (apply Z.ltb_lt;rewrite <-Count;exact Inside).
  rewrite Bound in Run;cbn [bind] in Run.
  change (tierA array (W 0)) with (tier0 array) in Run.
  destruct (ld32 (heap s) (tier0 array) (locals s 0)) as [value|error] eqn:Read;cbn [bind] in Run;[|discriminate].
  injection Run as Signal State;subst r final;split;[|reflexivity].
  rewrite (front_dense_read_result (heap s) array (locals s 0) value Read);reflexivity.
Qed.
Theorem front_id_get_dense_invoke p fuel name array counter sparse findName s i values final :
  lookup p name=Some (exactFrontIdGet array counter sparse findName) ->
  U i<U (readWord (heap s) (tier0 1) counter) ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) ->
  values=[frontDenseRead (heap s) array i] /\ final=s.
Proof.
  intros Lookup Inside Run;apply invoke_body with (fd:=exactFrontIdGet array counter sparse findName) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdGetBody array counter sparse findName)
    (State (heap s) (localsInit [i]))=Ok(r,last)) in Body.
  destruct (front_id_get_dense p (exec p fuel) array counter sparse findName (State (heap s) (localsInit [i])) r last Inside Body)
    as [Signal State];subst r last final;split;[exact Values|destruct s;reflexivity].
Qed.
Print Assumptions front_id_get_dense_invoke.
End AguaLFrontIdGet.
