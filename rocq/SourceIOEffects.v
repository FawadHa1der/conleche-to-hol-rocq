(** Typed external replies for the source IO control flow.  A finite run
    observes a potentially unbounded program, so no artificial fuel failure
    is inserted into the streaming parser.  OS replies are explicit; these
    rules do not claim a refinement of the operating system itself. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Logic.Eqdep_dec.
From ConLeche Require Import SourceProcessEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIOEffects.
Definition Text:=list nat.
Inductive Kind:=UnitKind|NatKind|BytesKind.
Definition kind_eq_dec(x y:Kind):{x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition Value k:Type:=match k with UnitKind=>unit|NatKind=>nat|BytesKind=>Text end.
Inductive Op:Kind->Type:=
 |UnitOp(op:SourceProcessEffects.Op):Op UnitKind
 |OpenRead(file:Text):Op NatKind
 |Read(handle chunk:nat):Op BytesKind
 |Metadata(file:Text):Op NatKind
 |MonoMs:Op NatKind|MonoNanos:Op NatKind|HardwareThreads:Op NatKind
 |ReadText(file:Text):Op BytesKind.
Definition fallible{k}(op:Op k):bool:=match op with
 |UnitOp op=>SourceProcessEffects.fallible op
 |MonoMs|MonoNanos|HardwareThreads=>false|_=>true end.
Definition success{k}(op:Op k):Value k->Prop:=match op with
 |Read _ chunk=>fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes
 |_=>fun _=>True end.
Definition Reply k:=(Text+Value k)%type.
Definition GoodReply{k}(op:Op k)(reply:Reply k):Prop:=match reply with
 |inl _=>fallible op=true|inr value=>success op value end.
CoInductive Program(A:Type):Type:=Return(value:A)|Raise(error:Text)|Panic(message:Text)
 |Call(k:Kind)(op:Op k)(next:Reply k->Program A)|Exit(code:nat).
Arguments Return{A} _.
Arguments Raise{A} _.
Arguments Panic{A} _.
Arguments Call{A k} _ _.
Arguments Exit{A} _.
Definition observe{A}(p:Program A):Program A:=match p with
 |Return value=>Return value|Raise error=>Raise error|Panic message=>Panic message
 |Call op next=>Call op next|Exit code=>Exit code end.
Lemma observe_eq A(p:Program A):observe p=p.
Proof. destruct p;reflexivity. Qed.
CoFixpoint bind{A B}(p:Program A)(next:A->Program B):Program B:=match p with
 |Return value=>next value|Raise error=>Raise error|Panic message=>Panic message|Exit code=>Exit code
 |Call op continuation=>Call op(fun reply=>bind(continuation reply)next)end.
CoFixpoint catch{A}(p:Program A)(handler:Text->Program A):Program A:=match p with
 |Return value=>Return value|Raise error=>handler error|Panic message=>Panic message|Exit code=>Exit code
 |Call op continuation=>Call op(fun reply=>catch(continuation reply)handler)end.
Lemma bind_unfold A B(p:Program A)(next:A->Program B):bind p next=match p with
 |Return value=>next value|Raise error=>Raise error|Panic message=>Panic message|Exit code=>Exit code
 |Call op continuation=>Call op(fun reply=>bind(continuation reply)next)end.
Proof.
 rewrite <-(observe_eq _ (bind p next));destruct p;try reflexivity.
 change(observe(next value)=next value);apply observe_eq.
Qed.
Definition request{k}(op:Op k):Program(Value k):=Call op(fun reply=>match reply with
 |inl error=>Raise error|inr value=>Return value end).
Inductive Event:=Response(k:Kind)(op:Op k)(reply:Reply k).
Arguments Response{k} _ _.
Definition Trace:=list Event.
Definition Outcome:=SourceProcessEffects.Outcome.
Abbreviation Normal:=SourceProcessEffects.Normal.
Abbreviation Fault:=SourceProcessEffects.Fault.
Abbreviation Halted:=SourceProcessEffects.Halted.
Inductive Runs{A}:Program A->Trace->Outcome A->Prop:=
 |Done:forall value,Runs(Return value)[](Normal value)
 |Failed:forall error,Runs(Raise error)[](Fault error)
 |Exited:forall code,Runs(Exit code)[](Halted code)
 |Replied:forall k(op:Op k)next reply trace out,
   GoodReply op reply->Runs(next reply)trace out->Runs(Call op next)(Response op reply::trace)out.
Theorem call_inv A k(op:Op k)(next:Reply k->Program A)trace out:
 Runs(Call op next)trace out->exists reply rest,trace=Response op reply::rest /\
 GoodReply op reply /\ Runs(next reply)rest out.
Proof.
 intro Run;inversion Run;subst.
 apply (Eqdep_dec.inj_pair2_eq_dec Kind kind_eq_dec) in H0.
 apply (Eqdep_dec.inj_pair2_eq_dec Kind kind_eq_dec) in H2.
 subst;exists reply,trace0;repeat split;assumption.
Qed.
Theorem bind_normal A B(p:Program A)(next:A->Program B)before value after out:
 Runs p before(Normal value)->Runs(next value)after out->Runs(bind p next)(before++after)out.
Proof.
 intro Run;remember(Normal value)as outcome eqn:Equal;revert value Equal.
 induction Run;intros returned Equal Next;inversion Equal;subst;
 rewrite bind_unfold;cbn[app];[exact Next|].
 constructor;[assumption|eapply IHRun;eauto].
Qed.
Theorem bind_fault A B(p:Program A)(next:A->Program B)trace error:
 Runs p trace(Fault error)->Runs(bind p next)trace(Fault error).
Proof.
 intro Run;remember(Fault error)as outcome eqn:Equal;revert error Equal.
 induction Run;intros thrown Equal;inversion Equal;subst;
 rewrite bind_unfold;constructor;eauto.
Qed.
Theorem bind_exit A B(p:Program A)(next:A->Program B)trace code:
 Runs p trace(Halted code)->Runs(bind p next)trace(Halted code).
Proof.
 intro Run;remember(Halted code)as outcome eqn:Equal;revert code Equal.
 induction Run;intros exited Equal;inversion Equal;subst;
 rewrite bind_unfold;constructor;eauto.
Qed.
Theorem bind_normal_inv A B(p:Program A)(next:A->Program B)trace value:
 Runs(bind p next)trace(Normal value)->
 exists returned before after,trace=before++after /\
 Runs p before(Normal returned) /\ Runs(next returned)after(Normal value).
Proof.
 revert p;induction trace as[|event trace IH];intro p;destruct p as[returned|error|message|k op continuation|code];
 rewrite bind_unfold;intro Run.
 all:try solve[exists returned,[],[];repeat split;[constructor|exact Run]].
 all:try solve[exists returned,[],(event::trace);repeat split;[constructor|exact Run]].
 all:try solve[inversion Run].
 all:destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]];try discriminate.
 inversion Events;subst event rest.
 destruct(IH(continuation reply)Next)as[returned[before[after[Equal[First Last]]]]].
 exists returned,(Response op reply::before),after;split;[cbn[app];congruence|].
 split;[constructor;assumption|exact Last].
Qed.
Fixpoint embed{A}(p:SourceProcessEffects.Program A):Program A:=match p with
 |SourceProcessEffects.Return value=>Return value
 |SourceProcessEffects.Raise error=>Raise error
 |SourceProcessEffects.Call op next=>Call(UnitOp op)(fun reply=>embed(next reply))
 |SourceProcessEffects.Exit code=>Exit code end.
Definition embedEvent(event:SourceProcessEffects.Op*SourceProcessEffects.Reply):Event:=
 Response(UnitOp(fst event))(snd event).
Theorem embed_runs A(p:SourceProcessEffects.Program A)trace out:
 SourceProcessEffects.Runs p trace out->Runs(embed p)(map embedEvent trace)out.
Proof. intro Run;induction Run;cbn[embed map embedEvent fst snd];constructor;assumption. Qed.
End SourceIOEffects.
Print Assumptions SourceIOEffects.bind_normal.
Print Assumptions SourceIOEffects.bind_normal_inv.
Print Assumptions SourceIOEffects.embed_runs.
