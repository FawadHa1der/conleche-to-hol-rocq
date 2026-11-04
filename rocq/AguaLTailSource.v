(** Source semantics of the exact optimized Call; Return pattern. Distinct
    destination names make the return list the padded/truncated callee
    results, including the empty-result fallthrough case. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompileValues AguaLParameterState AguaLCallSource.
Import ListNotations X64Words AguaLCompileValues AguaLParameterState AguaLCallSource.
Set Implicit Arguments.
Module AguaLTailSource.
Fixpoint takeResults n (vs:list word) := match n with 0=>[]|Datatypes.S n=>hd (W 0) vs::takeResults n (tl vs) end.
Lemma take_results_length n vs : length (takeResults n vs)=n.
Proof. revert vs; induction n; intro vs; cbn [takeResults length]; [reflexivity|rewrite IHn; reflexivity]. Qed.
Lemma take_results_nth n vs j : (j<n)%nat -> nth j (takeResults n vs) (W 0)=nth j vs (W 0).
Proof.
  revert vs j; induction n; intros vs j J; [lia|].
  destruct j as [|j].
  - destruct vs; reflexivity.
  - cbn [takeResults nth]; rewrite IHn by lia; destruct vs; [destruct j; reflexivity|reflexivity].
Qed.
Lemma ret_vars_shape es xs : retVars es xs=true -> es=map AguaL.Var xs.
Proof.
  revert xs; induction es as [|e es IH]; intros xs Shape.
  - destruct xs; [reflexivity|discriminate].
  - destruct xs as [|x xs]; [destruct e; discriminate|].
    destruct e; try discriminate; cbn [retVars] in Shape; apply andb_true_iff in Shape; destruct Shape as [Head Tail].
  apply Nat.eqb_eq in Head; subst; cbn [map]; rewrite (IH xs Tail); reflexivity.
Qed.
Lemma tail_nodup xs : nodupNat xs=true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; cbn [nodupNat]; intro Good; [constructor|].
  apply andb_true_iff in Good; destruct Good as [Fresh Rest]; apply negb_true_iff in Fresh; constructor; [|apply IH,Rest].
  intro Member; assert (existsb (Nat.eqb x) xs=true) by (apply existsb_exists; exists x; split; [exact Member|apply Nat.eqb_refl]); congruence.
Qed.
Lemma eval_args_variables xs l : AguaL.evalArgs (map AguaL.Var xs) l=AguaL.Ok (map (AguaL.locals l) xs).
Proof. induction xs; cbn [map AguaL.evalArgs AguaL.evalE AguaL.bind]; [reflexivity|rewrite IHxs; reflexivity]. Qed.
Lemma return_assigned_locals xs l vs : NoDup xs ->
  map (AguaL.locals (AguaL.setLocs l xs vs)) xs=takeResults (length xs) vs.
Proof.
  revert l vs; induction xs as [|x xs IH]; intros l vs Unique; [reflexivity|].
  inversion Unique as [|head tail Fresh Rest]; subst.
  cbn [AguaL.setLocs map takeResults length]; rewrite setLocs_outside by exact Fresh.
  cbn [AguaL.setLoc AguaL.locals]; rewrite Nat.eqb_refl,IH by exact Rest; reflexivity.
Qed.
Theorem tail_source_success p fuel xs f args es fd l vs signal t : AguaL.lookup p f=Some fd ->
  AguaL.evalArgs args l=AguaL.Ok vs -> retVars es xs=true -> nodupNat xs=true ->
  AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))=AguaL.Ok (signal,t) ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l=
  AguaL.Ok (AguaL.Returned (takeResults (length xs) (AguaL.retVal signal)),
    AguaL.setLocs (AguaL.State (AguaL.heap t) (AguaL.locals l)) xs (AguaL.retVal signal)).
Proof.
  intros Lookup Args Shape Unique Body; pose proof (@call_source_success p fuel xs f args fd l vs signal t Lookup Args Body) as Call.
  cbn [AguaL.step]; rewrite Args; unfold AguaL.bind,AguaL.invoke; rewrite Lookup,Body; cbn [AguaL.bind AguaL.step].
  rewrite (@ret_vars_shape es xs Shape),eval_args_variables,return_assigned_locals by (apply tail_nodup,Unique).
  reflexivity.
Qed.
Print Assumptions tail_source_success.
End AguaLTailSource.
