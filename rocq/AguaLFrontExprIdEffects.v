(** A decidable source footprint for the actual dense/sparse ID functions.
    The certificate checks syntax only; its execution frame is proved below. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStage AguaLFrontExprIdFrame AguaLArenaNameLevelState.
Import ListNotations X64Words AguaL AguaLBceState AguaLStage AguaLFrontExprIdFrame AguaLArenaNameLevelState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprIdEffects.
Definition frontExprIdArrayb a := existsb (Nat.eqb a) [66;74]%nat.
Definition frontExprIdCounterb i := existsb (eqb i) [W 69;W 72].
Definition frontExprIdStoreb a i := frontExprIdArrayb a ||
  (Nat.eqb a 1 && match i with Const x=>frontExprIdCounterb x | _=>false end).
Fixpoint frontExprIdSafeb (calls:string->bool) c := match c with
| Skip | Assign _ _ | Break | Return _ | Stop _=>true
| St64 a i _=>frontExprIdStoreb a i
| St32T a _ _ _=>frontExprIdArrayb a
| Seq a b | Ite _ a b=>frontExprIdSafeb calls a && frontExprIdSafeb calls b
| While _ a=>frontExprIdSafeb calls a
| Call _ f _=>calls f
| _=>false
end.
Theorem front_expr_id_arrayb a : frontExprIdArrayb a=true <-> FrontExprIdArray a.
Proof.
  unfold frontExprIdArrayb,FrontExprIdArray;rewrite existsb_exists;split.
  - intros [b [In Eq]];apply Nat.eqb_eq in Eq;subst b;exact In.
  - intro In;exists a;split;[exact In|apply Nat.eqb_refl].
Qed.
Theorem front_expr_id_counterb i : frontExprIdCounterb i=true <-> FrontExprIdCounter i.
Proof.
  unfold frontExprIdCounterb,FrontExprIdCounter;rewrite existsb_exists;split.
  - intros [j [In Eq]];apply eqb_spec in Eq;subst j;exact In.
  - intro In;exists i;split;[exact In|apply X64Words.eqb_refl].
Qed.
Theorem front_expr_id_store_effect a e s i v : frontExprIdStoreb a e=true ->
  evalE e s=Ok i -> FrontExprIdFrame (heap s) (set64 (heap s) (tier0 a) i v).
Proof.
  unfold frontExprIdStoreb;rewrite orb_true_iff;intros [Array|Control] Eval.
  - apply front_expr_id_frame_word;apply front_expr_id_arrayb;exact Array.
  - apply andb_true_iff in Control as [A Index];apply Nat.eqb_eq in A;subst a.
    destruct e;try discriminate;cbn [evalE] in Eval;injection Eval as Same;subst i.
    apply front_expr_id_frame_counter,front_expr_id_counterb;exact Index.
Qed.
Definition FrontExprIdClosed calls p := forall name fd,calls name=true -> lookup p name=Some fd -> frontExprIdSafeb calls (body fd)=true.
Ltac front_eval Run := repeat match type of Run with
| context[evalE ?e ?s]=>destruct (evalE e s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalArgs ?es ?s]=>destruct (evalArgs es s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalC ?c ?s]=>destruct (evalC c s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
end.
Theorem front_expr_id_step_frame calls p k : FrontExprIdClosed calls p ->
  (forall c s r final,frontExprIdSafeb calls c=true -> k c s=Ok (r,final) -> FrontExprIdFrame (heap s) (heap final)) ->
  forall c s r final,frontExprIdSafeb calls c=true -> step p k c s=Ok (r,final) -> FrontExprIdFrame (heap s) (heap final).
Proof.
  intros Closed K c;induction c;intros initial r final Safe Run;cbn [frontExprIdSafeb] in Safe;try discriminate;cbn [step] in Run.
  - injection Run as Signal State;subst r final;apply front_expr_id_frame_refl.
  - front_eval Run;injection Run as Signal State;subst r final;apply front_expr_id_frame_refl.
  - front_eval Run;destruct (bound w (words (heap initial) (tier0 n))) eqn:Inside;[|discriminate].
    injection Run as Signal State;subst r final;cbn [heap setHeap];eapply front_expr_id_store_effect; eassumption.
  - apply andb_true_iff in Safe as [A B].
    destruct (step p k c1 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
    pose proof (IHc1 initial signal mid A First) as Frame;destruct signal.
    + eapply front_expr_id_frame_trans;[exact Frame|eapply IHc2;eassumption].
    + injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;exact Frame.
  - apply andb_true_iff in Safe as [A B];front_eval Run;destruct b;
      [eapply IHc1|eapply IHc2];eassumption.
  - front_eval Run;destruct b.
    + destruct (step p k c0 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
      pose proof (IHc initial signal mid Safe First) as Frame;destruct signal.
      * eapply front_expr_id_frame_trans;[exact Frame|exact (K (While c c0) mid r final Safe Run)].
      * injection Run as Signal State;subst r final;exact Frame.
      * injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;apply front_expr_id_frame_refl.
  - injection Run as Signal State;subst r final;apply front_expr_id_frame_refl.
  - front_eval Run;injection Run as Signal State;subst r final;apply front_expr_id_frame_refl.
  - front_eval Run.
    match type of Run with
    | context[invoke _ _ ?fn ?args ?start]=>
      unfold invoke in Run;destruct (lookup p fn) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate];
      destruct (k (body fd) (State (heap start) (localsInit args))) as [[signal mid]|error] eqn:Body;
      cbn [bind] in Run;[|discriminate];
      injection Run as Signal State;subst r final;rewrite setLocs_heap;
      change (FrontExprIdFrame (heap (State (heap start) (localsInit args))) (heap mid));
      eapply K;[eapply Closed;eassumption|exact Body]
    end.
  - front_eval Run;discriminate.
  - front_eval Run;destruct (U w0 / 2 <? Z.of_nat (List.length (words (heap initial) (tierA n w)))) eqn:Inside;[|discriminate].
    injection Run as Signal State;subst r final;cbn [heap setHeap];apply front_expr_id_frame_half;
      apply front_expr_id_arrayb;exact Safe.
Qed.
Theorem front_expr_id_exec_frame calls p : FrontExprIdClosed calls p -> forall fuel c s r final,
  frontExprIdSafeb calls c=true -> exec p fuel c s=Ok (r,final) -> FrontExprIdFrame (heap s) (heap final).
Proof.
  intros Closed fuel;induction fuel as [|fuel IH];intros c s r final Safe Run;[discriminate|].
  eapply front_expr_id_step_frame;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem front_expr_id_invoke_frame calls p name fuel args state values final :
  FrontExprIdClosed calls p -> calls name=true ->
  invoke p (exec p fuel) name args state=Ok (values,final) ->
  locals final=locals state /\ FrontExprIdFrame (heap state) (heap final).
Proof.
  intros Closed Allowed Run.
  unfold invoke in Run;destruct (lookup p name) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate].
  destruct (exec p fuel (body fd) (State (heap state) (localsInit args))) as [[signal mid]|error] eqn:Body;
    cbn [bind] in Run;[|discriminate].
  injection Run as Values Output;subst final;split;[reflexivity|].
  exact (front_expr_id_exec_frame calls p Closed fuel (body fd) (State (heap state) (localsInit args)) signal mid
    (Closed name fd Allowed Lookup) Body).
Qed.
Theorem front_expr_id_invoke_state calls p name fuel args state values final names levels :
  FrontExprIdClosed calls p -> calls name=true -> NameLevelState names levels (heap state) ->
  invoke p (exec p fuel) name args state=Ok (values,final) ->
  locals final=locals state /\ NameLevelState names levels (heap final).
Proof.
  intros Closed Allowed Initial Run;destruct (front_expr_id_invoke_frame calls p name fuel args state values final Closed Allowed Run)
    as [Locals Frame];split;[exact Locals|exact (front_expr_id_shared_state names levels _ _ Frame Initial)].
Qed.
Print Assumptions front_expr_id_invoke_state.
Print Assumptions front_expr_id_exec_frame.
End AguaLFrontExprIdEffects.
