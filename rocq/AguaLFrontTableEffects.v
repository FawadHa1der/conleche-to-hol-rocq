(** A decidable source-write footprint protects a particular frontend table.
    Actual function closure is checked separately against the pinned program. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStage AguaLArenaMemoLayout AguaLFrontTableFrame AguaLFrontTableWrites.
Import ListNotations X64Words AguaL AguaLBceState AguaLStage AguaLArenaMemoLayout AguaLFrontTableFrame AguaLFrontTableWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableEffects.
Section Table.
Variable array:nat.
Variable counter:word.
Variable schema:memoSchema.
Definition frontTableArrayb a := negb (Nat.eqb a array) && negb (Nat.eqb a (memoArray schema)) && negb (Nat.eqb a 1).
Definition frontTableStoreb a i := frontTableArrayb a ||
  (Nat.eqb a 1 && negb (Nat.eqb array 1) && negb (Nat.eqb (memoArray schema) 1) &&
    match i with Const x=>negb (eqb counter x) && negb (eqb (memoControl schema) x) | _=>false end).
Fixpoint frontTableSafeb (calls:string->bool) c := match c with
| Skip | Assign _ _ | Break | Return _ | Stop _=>true
| St64 a i _=>frontTableStoreb a i
| St32T a _ _ _=>frontTableArrayb a
| Seq a b | Ite _ a b=>frontTableSafeb calls a && frontTableSafeb calls b
| While _ a=>frontTableSafeb calls a
| Call _ f _=>calls f
| _=>false
end.
Lemma front_table_arrayb a : frontTableArrayb a=true <-> a<>array /\ a<>memoArray schema /\ a<>1%nat.
Proof. unfold frontTableArrayb;rewrite !andb_true_iff,!negb_true_iff,!Nat.eqb_neq;tauto. Qed.
Theorem front_table_store_effect a e s i v : frontTableStoreb a e=true ->
  evalE e s=Ok i -> FrontTableFrame array counter schema (heap s) (set64 (heap s) (tier0 a) i v).
Proof.
  unfold frontTableStoreb;rewrite orb_true_iff;intros [Array|Control] Eval.
  - apply front_table_arrayb in Array;apply front_table_frame_word;cbn [arr tier0];intuition.
  - apply andb_true_iff in Control as [Ctl Index].
    apply andb_true_iff in Ctl as [Ctl Memo];apply andb_true_iff in Ctl as [A Dense].
    apply Nat.eqb_eq in A;subst a;apply negb_true_iff in Dense,Memo;apply Nat.eqb_neq in Dense,Memo.
    destruct e;try discriminate;cbn [evalE] in Eval;injection Eval as Same;subst i.
    apply andb_true_iff in Index as [Counter Stamp];apply negb_true_iff in Counter,Stamp;
      apply eqb_false in Counter,Stamp;apply front_table_frame_control;assumption.
Qed.
Definition FrontTableClosed calls p := forall name fd,calls name=true -> lookup p name=Some fd -> frontTableSafeb calls (body fd)=true.
Ltac table_eval Run := repeat match type of Run with
| context[evalE ?e ?s]=>destruct (evalE e s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalArgs ?es ?s]=>destruct (evalArgs es s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalC ?c ?s]=>destruct (evalC c s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
end.
Theorem front_table_step_frame calls p k : FrontTableClosed calls p ->
  (forall c s r final,frontTableSafeb calls c=true -> k c s=Ok (r,final) -> FrontTableFrame array counter schema (heap s) (heap final)) ->
  forall c s r final,frontTableSafeb calls c=true -> step p k c s=Ok (r,final) -> FrontTableFrame array counter schema (heap s) (heap final).
Proof.
  intros Closed K c;induction c;intros initial r final Safe Run;cbn [frontTableSafeb] in Safe;try discriminate;cbn [step] in Run.
  - injection Run as Signal State;subst r final;apply front_table_frame_refl.
  - table_eval Run;injection Run as Signal State;subst r final;apply front_table_frame_refl.
  - table_eval Run;destruct (bound w (words (heap initial) (tier0 n))) eqn:Inside;[|discriminate].
    injection Run as Signal State;subst r final;cbn [heap setHeap];eapply front_table_store_effect; eassumption.
  - apply andb_true_iff in Safe as [A B].
    destruct (step p k c1 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
    pose proof (IHc1 initial signal mid A First) as Frame;destruct signal.
    + eapply front_table_frame_trans;[exact Frame|eapply IHc2;eassumption].
    + injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;exact Frame.
  - apply andb_true_iff in Safe as [A B];table_eval Run;destruct b;
      [eapply IHc1|eapply IHc2];eassumption.
  - table_eval Run;destruct b.
    + destruct (step p k c0 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
      pose proof (IHc initial signal mid Safe First) as Frame;destruct signal.
      * eapply front_table_frame_trans;[exact Frame|exact (K (While c c0) mid r final Safe Run)].
      * injection Run as Signal State;subst r final;exact Frame.
      * injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;apply front_table_frame_refl.
  - injection Run as Signal State;subst r final;apply front_table_frame_refl.
  - table_eval Run;injection Run as Signal State;subst r final;apply front_table_frame_refl.
  - table_eval Run.
    match type of Run with
    | context[invoke _ _ ?fn ?args ?start]=>
      unfold invoke in Run;destruct (lookup p fn) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate];
      destruct (k (body fd) (State (heap start) (localsInit args))) as [[signal mid]|error] eqn:Body;
      cbn [bind] in Run;[|discriminate];
      injection Run as Signal State;subst r final;rewrite setLocs_heap;
      change (FrontTableFrame array counter schema (heap (State (heap start) (localsInit args))) (heap mid));
      eapply K;[eapply Closed;eassumption|exact Body]
    end.
  - table_eval Run;discriminate.
  - table_eval Run;destruct (U w0 / 2 <? Z.of_nat (List.length (words (heap initial) (tierA n w)))) eqn:Inside;[|discriminate].
    injection Run as Signal State;subst r final;cbn [heap setHeap];apply front_table_frame_half;apply front_table_arrayb in Safe;cbn [arr tierA];intuition.
Qed.
Theorem front_table_exec_frame calls p : FrontTableClosed calls p -> forall fuel c s r final,
  frontTableSafeb calls c=true -> exec p fuel c s=Ok (r,final) -> FrontTableFrame array counter schema (heap s) (heap final).
Proof.
  intros Closed fuel;induction fuel as [|fuel IH];intros c s r final Safe Run;[discriminate|].
  eapply front_table_step_frame;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem front_table_invoke_frame calls p name fuel args state values final :
  FrontTableClosed calls p -> calls name=true ->
  invoke p (exec p fuel) name args state=Ok (values,final) ->
  locals final=locals state /\ FrontTableFrame array counter schema (heap state) (heap final).
Proof.
  intros Closed Allowed Run.
  unfold invoke in Run;destruct (lookup p name) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate].
  destruct (exec p fuel (body fd) (State (heap state) (localsInit args))) as [[signal mid]|error] eqn:Body;
    cbn [bind] in Run;[|discriminate].
  injection Run as Values Output;subst final;split;[reflexivity|].
  exact (front_table_exec_frame calls p Closed fuel (body fd) (State (heap state) (localsInit args)) signal mid
    (Closed name fd Allowed Lookup) Body).
Qed.
End Table.
Print Assumptions front_table_invoke_frame.
End AguaLFrontTableEffects.
