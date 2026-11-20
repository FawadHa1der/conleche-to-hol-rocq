(** A finite model of the actual metadata scan, defined entirely from physical
    pool words and the already proved level hasParam reader. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool AguaLArenaProbe
 AguaLArenaPoolReadback AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPool AguaLArenaProbe
 AguaLArenaPoolReadback AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListReadModel.
Fixpoint universeListParamFuel fuel table m o i h:=match fuel with
|O=>h|Datatypes.S n=>universeListParamFuel n table m o(add i(W 1))
 (evalBin BOr h(levelHasParam table m(poolRead m(add o i))))end.
Definition universeListParamFrom table m o l i h:=universeListParamFuel(Z.to_nat(U l-U i))table m o i h.
Definition universeListParam table m o l:=universeListParamFrom table m o l(W 0)(W 0).
Definition universeListParamAt table s:=universeListParamFrom table(heap s)(locals s 1)(locals s 2)(locals s 12)(locals s 7).
Local Opaque U W.
Theorem universe_list_param_equation table m o l i h:universeListParamFrom table m o l i h=
 if U i<?U l then universeListParamFrom table m o l(add i(W 1))
 (evalBin BOr h(levelHasParam table m(poolRead m(add o i))))else h.
Proof.
 unfold universeListParamFrom;destruct(U i<?U l)eqn:Less.
 - rewrite probe_budget_next by(now apply Z.ltb_lt);reflexivity.
 - apply Z.ltb_ge in Less;replace(Z.to_nat(U l-U i))with 0%nat by lia;reflexivity.
Qed.
Theorem universe_list_param_fuel_words n table m o i h:
 universeListParamFuel n table m o i h=fold_left(fun acc u=>evalBin BOr acc(levelHasParam table m u))(poolWordsFrom n m o i)h.
Proof. revert i h;induction n;intros i h;[reflexivity|cbn[universeListParamFuel poolWordsFrom fold_left];apply IHn]. Qed.
Theorem universe_list_param_words table m o l:
 universeListParam table m o l=fold_left(fun acc u=>evalBin BOr acc(levelHasParam table m u))(poolWords m o l)(W 0).
Proof. unfold universeListParam,universeListParamFrom;change(U(W 0))with 0;rewrite Z.sub_0_r;apply universe_list_param_fuel_words. Qed.
End AguaLArenaUniverseListReadModel.
Print Assumptions AguaLArenaUniverseListReadModel.universe_list_param_words.
