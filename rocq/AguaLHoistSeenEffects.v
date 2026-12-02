(** Exact visited-memo write footprint through recursive calls and loops. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStage AguaLHoistSeenOnly AguaLArenaMemory.
Import ListNotations X64Words AguaL AguaLBceState AguaLStage AguaLHoistSeenOnly AguaLArenaMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSeenEffects.
Definition seenStoreb a i:=Nat.eqb a 75 ||
 (Nat.eqb a 1 && match i with Const x=>X64Words.eqb x(W 73)||X64Words.eqb x(W 74)|_=>false end).
Fixpoint seenSafeb(calls:string->bool)c:=match c with
 |Skip|Assign _ _|Break|Return _|Stop _=>true
 |St64 a i _=>seenStoreb a i
 |Seq a b|Ite _ a b=>seenSafeb calls a&&seenSafeb calls b
 |While _ a=>seenSafeb calls a
 |Call _ f _=>calls f
 |_=>false end.
Theorem seen_store_effect a e s i v:seenStoreb a e=true->evalE e s=Ok i->SeenOnly(heap s)(set64(heap s)(tier0 a)i v).
Proof.
 unfold seenStoreb;rewrite orb_true_iff;intros[Array|Control]Eval.
 - apply Nat.eqb_eq in Array;subst a;apply AguaLHoistSeenOnly.array_write.
 - apply andb_true_iff in Control as[A Index];apply Nat.eqb_eq in A;subst a.
   destruct e;try discriminate;cbn[evalE]in Eval;injection Eval as Same;subst i.
   apply AguaLHoistSeenOnly.control_write;apply orb_true_iff in Index;destruct Index as[First|Second].
   + left;apply X64Words.eqb_spec;exact First.
   + right;apply X64Words.eqb_spec;exact Second.
Qed.
Definition SeenClosed calls p := forall name fd,calls name=true -> lookup p name=Some fd -> seenSafeb calls (body fd)=true.
Definition seenProgramSafeb calls(p:program):=forallb(fun entry=>negb(calls(fst entry))||seenSafeb calls(body(snd entry)))p.
Theorem seen_program_closed calls p:seenProgramSafeb calls p=true->SeenClosed calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[seenProgramSafeb forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found.
   rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
Ltac seen_eval Run := repeat match type of Run with
| context[evalE ?e ?s]=>destruct (evalE e s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalArgs ?es ?s]=>destruct (evalArgs es s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
| context[evalC ?c ?s]=>destruct (evalC c s) as [?|?] eqn:?;cbn [bind] in Run;try discriminate
end.
Theorem seen_step_frame calls p k : SeenClosed calls p ->
  (forall c s r final,seenSafeb calls c=true -> k c s=Ok (r,final) -> SeenOnly (heap s) (heap final)) ->
  forall c s r final,seenSafeb calls c=true -> step p k c s=Ok (r,final) -> SeenOnly (heap s) (heap final).
Proof.
  intros Closed K c;induction c;intros initial r final Safe Run;cbn [seenSafeb] in Safe;try discriminate;cbn [step] in Run.
  - injection Run as Signal State;subst r final;apply AguaLHoistSeenOnly.refl.
  - seen_eval Run;injection Run as Signal State;subst r final;apply AguaLHoistSeenOnly.refl.
  - seen_eval Run;destruct (bound w (words (heap initial) (tier0 n))) eqn:Inside;[|discriminate].
    injection Run as Signal State;subst r final;cbn [heap setHeap];eapply seen_store_effect; eassumption.
  - apply andb_true_iff in Safe as [A B].
    destruct (step p k c1 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
    pose proof (IHc1 initial signal mid A First) as Frame;destruct signal.
    + eapply AguaLHoistSeenOnly.trans;[exact Frame|eapply IHc2;eassumption].
    + injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;exact Frame.
  - apply andb_true_iff in Safe as [A B];seen_eval Run;destruct b;
      [eapply IHc1|eapply IHc2];eassumption.
  - seen_eval Run;destruct b.
    + destruct (step p k c0 initial) as [[signal mid]|error] eqn:First;cbn [bind] in Run;[|discriminate].
      pose proof (IHc initial signal mid Safe First) as Frame;destruct signal.
      * eapply AguaLHoistSeenOnly.trans;[exact Frame|exact (K (While c c0) mid r final Safe Run)].
      * injection Run as Signal State;subst r final;exact Frame.
      * injection Run as Signal State;subst r final;exact Frame.
    + injection Run as Signal State;subst r final;apply AguaLHoistSeenOnly.refl.
  - injection Run as Signal State;subst r final;apply AguaLHoistSeenOnly.refl.
  - seen_eval Run;injection Run as Signal State;subst r final;apply AguaLHoistSeenOnly.refl.
  - seen_eval Run.
    match type of Run with
    | context[invoke _ _ ?fn ?args ?start]=>
      unfold invoke in Run;destruct (lookup p fn) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate];
      destruct (k (body fd) (State (heap start) (localsInit args))) as [[signal mid]|error] eqn:Body;
      cbn [bind] in Run;[|discriminate];
      injection Run as Signal State;subst r final;rewrite setLocs_heap;
      change (SeenOnly (heap (State (heap start) (localsInit args))) (heap mid));
      eapply K;[eapply Closed;eassumption|exact Body]
    end.
  - seen_eval Run;discriminate.
Qed.
Theorem seen_exec_frame calls p : SeenClosed calls p -> forall fuel c s r final,
  seenSafeb calls c=true -> exec p fuel c s=Ok (r,final) -> SeenOnly (heap s) (heap final).
Proof.
  intros Closed fuel;induction fuel as [|fuel IH];intros c s r final Safe Run;[discriminate|].
  eapply seen_step_frame;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem seen_invoke_frame calls p name fuel args state values final :
  SeenClosed calls p -> calls name=true ->
  invoke p (exec p fuel) name args state=Ok (values,final) ->
  locals final=locals state /\ SeenOnly (heap state) (heap final).
Proof.
  intros Closed Allowed Run.
  unfold invoke in Run;destruct (lookup p name) as [fd|] eqn:Lookup;cbn [bind] in Run;[|discriminate].
  destruct (exec p fuel (body fd) (State (heap state) (localsInit args))) as [[signal mid]|error] eqn:Body;
    cbn [bind] in Run;[|discriminate].
  injection Run as Values Output;subst final;split;[reflexivity|].
  exact (seen_exec_frame calls p Closed fuel (body fd) (State (heap state) (localsInit args)) signal mid
    (Closed name fd Allowed Lookup) Body).
Qed.
Print Assumptions seen_invoke_frame.
Print Assumptions seen_exec_frame.
End AguaLHoistSeenEffects.
