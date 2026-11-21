(** Closed source-call footprints prove exact heap preservation, including
    recursive loops and scan8. No extensionality principle is used. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly.
Unset Implicit Arguments.
Module AguaLReadOnlyCalls.
Fixpoint readOnlyCallsb(calls:string->bool)c:=match c with
 |Skip|Assign _ _|Break|Return _|Stop _|Scan8 _ _ _ _ _=>true
 |Seq a b|Ite _ a b=>readOnlyCallsb calls a&&readOnlyCallsb calls b
 |While _ a=>readOnlyCallsb calls a
 |Call _ name _=>calls name
 |_=>false end.
Definition ReadOnlyClosed calls p:=forall name fd,calls name=true->lookup p name=Some fd->readOnlyCallsb calls(body fd)=true.
Definition readOnlyProgramb calls(p:program):=forallb(fun entry=>negb(calls(fst entry))||readOnlyCallsb calls(body(snd entry)))p.
Theorem read_only_program_closed calls p:readOnlyProgramb calls p=true->ReadOnlyClosed calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[readOnlyProgramb forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found;rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
Theorem read_only_step calls p k:ReadOnlyClosed calls p->
 (forall c s r final,readOnlyCallsb calls c=true->k c s=Ok(r,final)->heap final=heap s)->
 forall c s r final,readOnlyCallsb calls c=true->step p k c s=Ok(r,final)->heap final=heap s.
Proof.
 intros Closed K c;induction c;intros initial r final Safe Run;cbn[readOnlyCallsb]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst;reflexivity.
 - read_eval Run;injection Run as Signal State;subst;reflexivity.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p k c1 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   pose proof(IHc1 initial signal mid A First)as Frame;destruct signal.
   + rewrite(IHc2 mid r final B Run);exact Frame.
   + injection Run as Signal State;subst;exact Frame.
   + injection Run as Signal State;subst;exact Frame.
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHc1|eapply IHc2];eassumption.
 - read_eval Run;destruct b.
   + destruct(step p k c0 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
     pose proof(IHc initial signal mid Safe First)as Frame;destruct signal.
     * rewrite(K(While c c0)mid r final Safe Run);exact Frame.
     * injection Run as Signal State;subst;exact Frame.
     * injection Run as Signal State;subst;exact Frame.
   + injection Run as Signal State;subst;reflexivity.
 - injection Run as Signal State;subst;reflexivity.
 - read_eval Run;injection Run as Signal State;subst;reflexivity.
 - read_eval Run;unfold invoke in Run.
   destruct(lookup p s)as[fd|]eqn:Lookup;cbn[bind]in Run;[|discriminate].
   destruct(k(body fd)(State(heap initial)(localsInit l1)))as[[signal mid]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   injection Run as Signal State;subst;rewrite setLocs_heap.
   exact(K(body fd)(State(heap initial)(localsInit l1))signal mid(Closed s fd Safe Lookup)Body).
 - read_eval Run;discriminate.
 - read_eval Run.
   destruct((U w<=?U w0)%Z&&
    (U w0<=?Z.of_nat(List.length(src8(heap initial)b)))%Z);[|discriminate].
   injection Run as Signal State;subst;reflexivity.
Qed.
Theorem read_only_exec calls p:ReadOnlyClosed calls p->forall fuel c s r final,
 readOnlyCallsb calls c=true->exec p fuel c s=Ok(r,final)->heap final=heap s.
Proof.
 intros Closed fuel;induction fuel as[|fuel IH];intros c s r final Safe Run;[discriminate|].
 eapply read_only_step;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem read_only_call calls p fuel name args s values final:
 ReadOnlyClosed calls p->calls name=true->invoke p(exec p fuel)name args s=Ok(values,final)->final=s.
Proof.
 intros Closed Allowed Run;unfold invoke in Run;destruct(lookup p name)as[fd|]eqn:Lookup;cbn[bind]in Run;[|discriminate].
 destruct(exec p fuel(body fd)(State(heap s)(localsInit args)))as[[signal mid]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Values Final;subst final.
 rewrite(read_only_exec calls p Closed fuel(body fd)(State(heap s)(localsInit args))signal mid(Closed name fd Allowed Lookup)Body).
 destruct s;reflexivity.
Qed.
End AguaLReadOnlyCalls.
Print Assumptions AguaLReadOnlyCalls.read_only_call.
