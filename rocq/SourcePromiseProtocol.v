(** Value-level control of task_manager::resolve in the pinned runtime:
    an unlocked fast check, acquisition of the shared mutex, a second
    check, publication, and unlock. Both normal resolution and promise
    deactivation use this path. Marking, dependency propagation and native
    object/atomic ownership require separate refinement. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseProtocol.
Section Payload.
Context(A:Type).
Inductive Phase:=Idle|Fast(value:option A)|Waiting(value:option A)|Checking(value:option A)
 |Publishing(value:option A)|Unlocking|Done.
Record State:=mkState{stored:option(option A);mutex:option nat;threads:nat->Phase}.
Definition replace(ts:nat->Phase)w p:=fun j=>if j=?w then p else ts j.
Definition change s w p value lock:=mkState value lock(replace(threads s)w p).
Definition update s w p:=change s w p(stored s)(mutex s).
Definition initial:=mkState None None(fun _=>Idle).
Definition owns p:=match p with Checking _|Publishing _|Unlocking=>true|_=>false end.
Definition Good s:=(forall w,owns(threads s w)=true<->mutex s=Some w) /\
 (forall w v,threads s w=Publishing v->stored s=None).
Inductive Event:=Silent|Resolved(value:option A)|Ignored(value:option A).
Definition invoke w value s:=match threads s w with
 |Idle|Done=>Some(update s w(Fast value))|_=>None end.
Definition tick w s:option(State*Event):=match threads s w with
 |Idle|Done=>None
 |Fast v=>match stored s with
   |None=>Some(update s w(Waiting v),Silent)
   |Some _=>Some(update s w Done,Ignored v)end
 |Waiting v=>match mutex s with
   |None=>Some(change s w(Checking v)(stored s)(Some w),Silent)
   |Some _=>Some(s,Silent)end
 |Checking v=>match stored s with
   |None=>Some(update s w(Publishing v),Silent)
   |Some _=>Some(update s w Unlocking,Ignored v)end
 |Publishing v=>Some(change s w Unlocking(Some v)(mutex s),Resolved v)
 |Unlocking=>Some(change s w Done(stored s)None,Silent)end.
Lemma same ts w p:replace ts w p w=p.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other ts w p j:j<>w->replace ts w p j=ts j.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma initial_good:Good initial.
Proof. split;[intro;split;discriminate|intros;discriminate]. Qed.
Lemma no_other s w:Good s->mutex s=Some w->forall j,j<>w->owns(threads s j)=false.
Proof.
 intros[Owners Empty]Lock j Different;destruct(owns(threads s j))eqn:Own;[|reflexivity].
 apply Owners in Own;rewrite Lock in Own;congruence.
Qed.
Lemma quiet s w p:Good s->owns(threads s w)=false->owns p=false->
 (forall v,p<>Publishing v)->Good(update s w p).
Proof.
 intros[Owners Empty]Before After NotPublish;split;intro j;unfold update,change;cbn[threads mutex stored].
 - destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same,After;split;[discriminate|intro Lock;apply Owners in Lock;rewrite Before in Lock;discriminate].
   + rewrite other by exact Different;apply Owners.
 - intros v At;destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same in At;exfalso;exact(NotPublish v At).
   + rewrite other in At by exact Different;eapply Empty;exact At.
Qed.
Lemma acquire s w p:Good s->mutex s=None->owns p=true->
 (forall v,p=Publishing v->stored s=None)->Good(change s w p(stored s)(Some w)).
Proof.
 intros[Owners Empty]Lock Own EmptyNew;split;intro j;cbn[change threads mutex stored].
 - destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same,Own;split;reflexivity.
   + rewrite other by exact Different;split.
     * intro Held;apply Owners in Held;rewrite Lock in Held;discriminate.
     * intro Equal;congruence.
 - intros v At;destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same in At;apply EmptyNew with(v:=v);exact At.
   + rewrite other in At by exact Different;eapply Empty;exact At.
Qed.
Lemma held s w p value:Good s->mutex s=Some w->owns p=true->
 (forall v,p=Publishing v->value=None)->Good(change s w p value(mutex s)).
Proof.
 intros Valid Lock Own EmptyNew;destruct Valid as[Owners Empty].
 assert(Others:forall j,j<>w->owns(threads s j)=false)by(exact(no_other s w(conj Owners Empty)Lock)).
 split;intro j;cbn[change threads mutex stored].
 - destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same,Own,Lock;split;reflexivity.
   + rewrite other by exact Different;apply Owners.
 - intros v At;destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same in At;apply EmptyNew with(v:=v);exact At.
   + rewrite other in At by exact Different;pose proof(Others j Different)as NotHeld;rewrite At in NotHeld;discriminate.
Qed.
Lemma release s w:Good s->mutex s=Some w->Good(change s w Done(stored s)None).
Proof.
 intros Valid Lock;destruct Valid as[Owners Empty].
 assert(Others:forall j,j<>w->owns(threads s j)=false)by(exact(no_other s w(conj Owners Empty)Lock)).
 split;intro j;cbn[change threads mutex stored].
 - destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same;split;discriminate.
   + rewrite other by exact Different;rewrite Others by exact Different;split;discriminate.
 - intros v At;destruct(Nat.eq_dec j w)as[->|Different].
   + rewrite same in At;discriminate.
   + rewrite other in At by exact Different;eapply Empty;exact At.
Qed.
Theorem invoke_good s w value out:Good s->invoke w value s=Some out->Good out.
Proof.
 intros Valid Run;unfold invoke in Run;destruct(threads s w)eqn:Thread;try discriminate;
 inversion Run;subst out;apply quiet;[exact Valid|rewrite Thread;reflexivity|reflexivity|intros;discriminate|
 exact Valid|rewrite Thread;reflexivity|reflexivity|intros;discriminate].
Qed.
Theorem tick_good s w out event:Good s->tick w s=Some(out,event)->Good out.
Proof.
 intros Valid Run;unfold tick in Run;destruct(threads s w)as[|v|v|v|v| |]eqn:Thread;try discriminate.
 - destruct(stored s);inversion Run;subst out event;apply quiet;
   [exact Valid|rewrite Thread;reflexivity|reflexivity|intros;discriminate|
    exact Valid|rewrite Thread;reflexivity|reflexivity|intros;discriminate].
 - destruct(mutex s)eqn:Lock;inversion Run;subst out event;[exact Valid|].
   apply acquire;[exact Valid|exact Lock|reflexivity|intros;discriminate].
 - assert(Lock:mutex s=Some w)by(apply(proj1(proj1 Valid w));rewrite Thread;reflexivity).
   destruct(stored s)eqn:Cell;inversion Run;subst out event;unfold update;apply held;
   [exact Valid|exact Lock|reflexivity|intros;discriminate|
    exact Valid|exact Lock|reflexivity|intros;exact Cell].
 - assert(Lock:mutex s=Some w)by(apply(proj1(proj1 Valid w));rewrite Thread;reflexivity).
   inversion Run;subst out event;apply held;[exact Valid|exact Lock|reflexivity|intros;discriminate].
 - assert(Lock:mutex s=Some w)by(apply(proj1(proj1 Valid w));rewrite Thread;reflexivity).
   inversion Run;subst out event;apply release;assumption.
Qed.
Theorem tick_retains s w out event value:Good s->tick w s=Some(out,event)->stored s=Some value->stored out=Some value.
Proof.
 intros Valid Run Stored;unfold tick in Run;destruct(threads s w)as[|v|v|v|v| |]eqn:Thread;try discriminate;
 try(rewrite Stored in Run);try(destruct(mutex s));inversion Run;subst;try exact Stored;try reflexivity.
 all:pose proof(proj2 Valid w v Thread)as Empty;rewrite Stored in Empty;discriminate.
Qed.
Inductive Runs:State->State->Prop:=
 |refl:forall s,Runs s s
 |call:forall s w value mid out,invoke w value s=Some mid->Runs mid out->Runs s out
 |step:forall s w event mid out,tick w s=Some(mid,event)->Runs mid out->Runs s out.
Theorem first_wins s out:Runs s out->Good s->Good out /\
 forall value,stored s=Some value->stored out=Some value.
Proof.
 intro Run;induction Run;intro Valid.
 - split;[exact Valid|intros;assumption].
 - destruct(IHRun(invoke_good _ _ _ _ Valid H))as[GoodOut Retains];split;[exact GoodOut|].
   intros value0 Stored;apply Retains;unfold invoke in H;destruct(threads s w);try discriminate;
   inversion H;subst mid;exact Stored.
 - destruct(IHRun(tick_good _ _ _ _ Valid H))as[GoodOut Retains];split;[exact GoodOut|].
   intros value Stored;apply Retains;eapply tick_retains;[exact Valid|exact H|exact Stored].
Qed.
End Payload.
End SourcePromiseProtocol.
Print Assumptions SourcePromiseProtocol.first_wins.
