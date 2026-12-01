(** The complete hoist call graph may only change its work arrays and
    high control cells. The checked footprint preserves every source store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStage AguaLHoistFrame AguaLArenaNameLevelState.
Import ListNotations X64Words AguaL AguaLBceState AguaLStage AguaLHoistFrame AguaLArenaNameLevelState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEffects.
Definition hoistStoreb a i:=(75<=?a)%nat ||
 (Nat.eqb a 1 && match i with Const x=>(73<=?U x)%Z|_=>false end).
Fixpoint hoistSafeb(calls:string->bool)c:=match c with
 |Skip|Assign _ _|Break|Return _|Stop _=>true
 |St64 a i _=>hoistStoreb a i
 |Seq a b|Ite _ a b=>hoistSafeb calls a&&hoistSafeb calls b
 |While _ a=>hoistSafeb calls a
 |Call _ f _=>calls f
 |_=>false end.
Theorem hoist_store_effect a e s i v:hoistStoreb a e=true->evalE e s=Ok i->HoistFrame(heap s)(set64(heap s)(tier0 a)i v).
Proof.
 unfold hoistStoreb;rewrite orb_true_iff;intros[Array|Control]Eval.
 - apply AguaLHoistFrame.array_write;apply Nat.leb_le;exact Array.
 - apply andb_true_iff in Control as[A Index];apply Nat.eqb_eq in A;subst a.
   destruct e;try discriminate;cbn[evalE]in Eval;injection Eval as Same;subst i.
   apply AguaLHoistFrame.control_write;apply Z.leb_le;exact Index.
Qed.
Definition HoistClosed calls p := forall name fd,calls name=true -> lookup p name=Some fd -> hoistSafeb calls (body fd)=true.
Definition hoistProgramSafeb calls(p:program):=forallb(fun entry=>negb(calls(fst entry))||hoistSafeb calls(body(snd entry)))p.
Theorem hoist_program_closed calls p:hoistProgramSafeb calls p=true->HoistClosed calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[hoistProgramSafeb forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found.
   rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
Ltac hoist_eval Run := repeat match type of Run with
| context[evalE ?e ?s]=>destruct (evalE e s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalArgs ?es ?s]=>destruct (evalArgs es s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalC ?c ?s]=>destruct (evalC c s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
end.
Theorem hoist_step_frame calls p k : HoistClosed calls p ->
  (forall c s r final,hoistSafeb calls c=true -> k c s=Ok (r,final) -> HoistFrame (heap s) (heap final)) ->
  forall c s r final,hoistSafeb calls c=true -> step p k c s=Ok (r,final) -> HoistFrame (heap s) (heap final).
Proof.
  intros Closed K c;induction c;intros initial r final Safe Run;cbn [hoistSafeb] in Safe;try discriminate;cbn [step] in Run.
  - injection Run as Signal State;subst r final;apply AguaLHoistFrame.refl.
  - hoist_eval Run;injection Run as Signal State;subst r final;apply AguaLHoistFrame.refl.
  - hoist_eval Run;destruct (bound w (words (heap initial) (tier0 n))) eqn:Inside;[|discriminate].
    injection Run as Signal State;subst r final;cbn [heap setHeap];eapply hoist_store_effect; eassumption.
  - apply andb_true_iff in Safe as [A B].
    destruct (step p k c1 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
    pose proof (IHc1 initial signal mid A First) as Frame;destruct signal.
    + eapply AguaLHoistFrame.trans;[exact Frame|eapply IHc2;eassumption].
    + injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;exact Frame.
  - apply andb_true_iff in Safe as [A B];hoist_eval Run;destruct b;
      [eapply IHc1|eapply IHc2];eassumption.
  - hoist_eval Run;destruct b.
    + destruct (step p k c0 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
      pose proof (IHc initial signal mid Safe First) as Frame;destruct signal.
      * eapply AguaLHoistFrame.trans;[exact Frame|exact (K (While c c0) mid r final Safe Run)].
      * injection Run as Signal State;subst r final;exact Frame.
      * injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;apply AguaLHoistFrame.refl.
  - injection Run as Signal State;subst r final;apply AguaLHoistFrame.refl.
  - hoist_eval Run;injection Run as Signal State;subst r final;apply AguaLHoistFrame.refl.
  - hoist_eval Run.
    match type of Run with
    | context[invoke _ _ ?fn ?args ?start]=>
      unfold invoke in Run;destruct (lookup p fn) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate];
      destruct (k (body fd) (State (heap start) (localsInit args))) as [[signal mid]|error] eqn:Body;
      cbn [bind] in Run;[|discriminate];
      injection Run as Signal State;subst r final;rewrite setLocs_heap;
      change (HoistFrame (heap (State (heap start) (localsInit args))) (heap mid));
      eapply K;[eapply Closed;eassumption|exact Body]
    end.
  - hoist_eval Run;discriminate.
Qed.
Theorem hoist_exec_frame calls p : HoistClosed calls p -> forall fuel c s r final,
  hoistSafeb calls c=true -> exec p fuel c s=Ok (r,final) -> HoistFrame (heap s) (heap final).
Proof.
  intros Closed fuel;induction fuel as [|fuel IH];intros c s r final Safe Run;[discriminate|].
  eapply hoist_step_frame;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem hoist_invoke_frame calls p name fuel args state values final :
  HoistClosed calls p -> calls name=true ->
  invoke p (exec p fuel) name args state=Ok (values,final) ->
  locals final=locals state /\ HoistFrame (heap state) (heap final).
Proof.
  intros Closed Allowed Run.
  unfold invoke in Run;destruct (lookup p name) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate].
  destruct (exec p fuel (body fd) (State (heap state) (localsInit args))) as [[signal mid]|error] eqn:Body;
    cbn [bind] in Run;[|discriminate].
  injection Run as Values Output;subst final;split;[reflexivity|].
  exact (hoist_exec_frame calls p Closed fuel (body fd) (State (heap state) (localsInit args)) signal mid
    (Closed name fd Allowed Lookup) Body).
Qed.
Theorem hoist_invoke_state calls p name fuel args state values final names levels :
  HoistClosed calls p -> calls name=true -> NameLevelState names levels (heap state) ->
  invoke p (exec p fuel) name args state=Ok (values,final) ->
  locals final=locals state /\ NameLevelState names levels (heap final).
Proof.
  intros Closed Allowed Initial Run;destruct (hoist_invoke_frame calls p name fuel args state values final Closed Allowed Run)
    as [Locals Frame];split;[exact Locals|exact (AguaLHoistFrame.shared names levels _ _ Frame Initial)].
Qed.
Print Assumptions hoist_invoke_state.
Print Assumptions hoist_exec_frame.
End AguaLHoistEffects.
