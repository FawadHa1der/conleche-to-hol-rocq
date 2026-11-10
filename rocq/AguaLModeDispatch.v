(** Exact source check() dispatcher. Calls consume one unit of recursive
    interpreter fuel; sequencing and mode tests do not invent extra fuel. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLModeDispatch.
Definition modeBranch g value callee args :=
  AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W value)))
    (AguaL.Seq (AguaL.Call [0%nat] callee args) (AguaL.Return [AguaL.Var 0])) AguaL.Skip.
Definition modeDispatch g := AguaL.Seq (modeBranch g 1 "check_a" [AguaL.Const (W 1)])
  (AguaL.Seq (modeBranch g 3 "check_a" [AguaL.Const (W 0)])
    (AguaL.Seq (modeBranch g 2 "check_b" []) (AguaL.Stop (AguaL.Const (W 0))))).
Definition firstResult (r:list word*AguaL.mem) := let '(vs,m):=r in ([hd (W 0) vs],m).
Theorem run_mode3 p g entry fuel m : AguaL.lookup p entry=Some (AguaL.FunDecl 0 1 (modeDispatch g)) ->
  AguaL.run p (Datatypes.S fuel) entry [] (AguaL.setGlobal m g (W 3))=
  AguaL.mapResult firstResult (AguaL.run p fuel "check_a" [W 0] (AguaL.setGlobal m g (W 3))).
Proof.
  intro Lookup.
  assert (One:AguaL.evalC (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W 1)))
    (AguaL.State (AguaL.setGlobal m g (W 3)) (AguaL.localsInit []))=AguaL.Ok false).
  { cbn [AguaL.evalC AguaL.evalE AguaL.bind AguaL.heap AguaL.globals AguaL.setGlobal]; rewrite Nat.eqb_refl; reflexivity. }
  assert (Three:AguaL.evalC (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W 3)))
    (AguaL.State (AguaL.setGlobal m g (W 3)) (AguaL.localsInit []))=AguaL.Ok true).
  { cbn [AguaL.evalC AguaL.evalE AguaL.bind AguaL.heap AguaL.globals AguaL.setGlobal]; rewrite Nat.eqb_refl; reflexivity. }
  unfold AguaL.run,AguaL.invoke; rewrite Lookup.
  cbn [AguaL.exec modeDispatch modeBranch AguaL.step AguaL.body AguaL.heap]; rewrite One; cbn [AguaL.bind].
  rewrite Three; cbn [AguaL.bind AguaL.evalArgs AguaL.evalE AguaL.invoke AguaL.mapResult firstResult].
  unfold AguaL.invoke,AguaL.mapResult.
  destruct (AguaL.lookup p "check_a") as [fd|]; [|reflexivity].
  cbn [AguaL.heap AguaL.locals].
  destruct (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.setGlobal m g (W 3)) (AguaL.localsInit [W 0]))) as [[signal state]|error];
    cbn [AguaL.bind AguaL.retVal AguaL.setLocs AguaL.setLoc AguaL.locals AguaL.heap firstResult]; [destruct signal; reflexivity|reflexivity].
Qed.
Print Assumptions run_mode3.
Theorem run_mode1 p g entry fuel m : AguaL.lookup p entry=Some (AguaL.FunDecl 0 1 (modeDispatch g)) ->
  AguaL.run p (Datatypes.S fuel) entry [] (AguaL.setGlobal m g (W 1))=
  AguaL.mapResult firstResult (AguaL.run p fuel "check_a" [W 1] (AguaL.setGlobal m g (W 1))).
Proof.
  intro Lookup.
  assert (One:AguaL.evalC (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W 1)))
    (AguaL.State (AguaL.setGlobal m g (W 1)) (AguaL.localsInit []))=AguaL.Ok true).
  { cbn [AguaL.evalC AguaL.evalE AguaL.bind AguaL.heap AguaL.globals AguaL.setGlobal]; rewrite Nat.eqb_refl; reflexivity. }
  unfold AguaL.run,AguaL.invoke; rewrite Lookup.
  cbn [AguaL.exec modeDispatch modeBranch AguaL.step AguaL.body AguaL.heap]; rewrite One.
  cbn [AguaL.bind AguaL.evalArgs AguaL.evalE AguaL.invoke AguaL.mapResult firstResult].
  unfold AguaL.invoke,AguaL.mapResult.
  destruct (AguaL.lookup p "check_a") as [fd|]; [|reflexivity].
  cbn [AguaL.heap AguaL.locals].
  destruct (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.setGlobal m g (W 1)) (AguaL.localsInit [W 1]))) as [[signal state]|error];
    cbn [AguaL.bind AguaL.retVal AguaL.setLocs AguaL.setLoc AguaL.locals AguaL.heap firstResult]; [destruct signal; reflexivity|reflexivity].
Qed.
Theorem run_mode2 p g entry fuel m : AguaL.lookup p entry=Some (AguaL.FunDecl 0 1 (modeDispatch g)) ->
  AguaL.run p (Datatypes.S fuel) entry [] (AguaL.setGlobal m g (W 2))=
  AguaL.mapResult firstResult (AguaL.run p fuel "check_b" [] (AguaL.setGlobal m g (W 2))).
Proof.
  intro Lookup.
  assert (One:AguaL.evalC (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W 1)))
    (AguaL.State (AguaL.setGlobal m g (W 2)) (AguaL.localsInit []))=AguaL.Ok false).
  { cbn [AguaL.evalC AguaL.evalE AguaL.bind AguaL.heap AguaL.globals AguaL.setGlobal]; rewrite Nat.eqb_refl; reflexivity. }
  assert (Three:AguaL.evalC (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W 3)))
    (AguaL.State (AguaL.setGlobal m g (W 2)) (AguaL.localsInit []))=AguaL.Ok false).
  { cbn [AguaL.evalC AguaL.evalE AguaL.bind AguaL.heap AguaL.globals AguaL.setGlobal]; rewrite Nat.eqb_refl; reflexivity. }
  assert (Two:AguaL.evalC (AguaL.Compare AguaL.Eq (AguaL.Glob g) (AguaL.Const (W 2)))
    (AguaL.State (AguaL.setGlobal m g (W 2)) (AguaL.localsInit []))=AguaL.Ok true).
  { cbn [AguaL.evalC AguaL.evalE AguaL.bind AguaL.heap AguaL.globals AguaL.setGlobal]; rewrite Nat.eqb_refl; reflexivity. }
  unfold AguaL.run,AguaL.invoke; rewrite Lookup.
  cbn [AguaL.exec modeDispatch modeBranch AguaL.step AguaL.body AguaL.heap]; rewrite One; cbn [AguaL.bind].
  rewrite Three; cbn [AguaL.bind]; rewrite Two; cbn [AguaL.bind AguaL.evalArgs AguaL.evalE AguaL.invoke AguaL.mapResult firstResult].
  unfold AguaL.invoke,AguaL.mapResult.
  destruct (AguaL.lookup p "check_b") as [fd|]; [|reflexivity].
  cbn [AguaL.heap AguaL.locals].
  destruct (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.setGlobal m g (W 2)) (AguaL.localsInit []))) as [[signal state]|error];
    cbn [AguaL.bind AguaL.retVal AguaL.setLocs AguaL.setLoc AguaL.locals AguaL.heap firstResult]; [destruct signal; reflexivity|reflexivity].
Qed.
Print Assumptions run_mode1.
Print Assumptions run_mode2.
End AguaLModeDispatch.
