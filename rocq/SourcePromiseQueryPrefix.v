(** Residual checker queries support a single interleaved worker run:
    each actual promise step advances suspended query prefixes, while
    each successful lookup advances exactly the selected continuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseQueryProgram SourcePromiseProtocol
 SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePromiseArrayHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseQueryPrefix.
Section Program.
Variables(hash:Name->nat)(base:SourceDeferredBase.BaseIdx)(below:nat)(A:Type).
Inductive Prefix:SourcePromiseQueryProgram.Program A->list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)->
 list SourceDeferredPromiseTrace.Observation->SourcePromiseQueryProgram.Program A->list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)->Prop:=
 |same:forall states program,Prefix program states[]program states
 |constant:forall states name continuation answer events residual out,
 SourceDeferredPromiseLookup.constant hash base states below name=Some answer->
 Prefix(continuation answer)states events residual out->
 Prefix(SourcePromiseQueryProgram.constant A name continuation)states(SourceDeferredPromiseTrace.Constant below name answer::events)residual out
 |table:forall states name continuation answer events residual out,
 SourceDeferredPromiseLookup.table hash base states below name=Some answer->
 Prefix(continuation answer)states events residual out->
 Prefix(SourcePromiseQueryProgram.table A name continuation)states(SourceDeferredPromiseTrace.Table below name answer::events)residual out
 |progress:forall states mid program events residual out,
 SourcePromiseArrayHistory.Step SourceDeferredPromiseLookup.Slot states mid->
 Prefix program mid events residual out->Prefix program states events residual out.
Theorem append program states first residual mid second final out:
 Prefix program states first residual mid->Prefix residual mid second final out->
 Prefix program states(first++second)final out.
Proof.
 intro Run;induction Run;intro Tail;cbn[app].
 - exact Tail.
 - eapply constant;[exact H|apply IHRun;exact Tail].
 - eapply table;[exact H|apply IHRun;exact Tail].
 - eapply progress;[exact H|apply IHRun;exact Tail].
Qed.
Theorem continued program states first residual mid second result out:
 Prefix program states first residual mid->
 SourcePromiseQueryProgram.Runs hash base below A residual mid second result out->
 SourcePromiseQueryProgram.Runs hash base below A program states(first++second)result out.
Proof.
 intro Run;induction Run;intro Tail;cbn[app].
 - exact Tail.
 - eapply SourcePromiseQueryProgram.read_constant;[exact H|apply IHRun;exact Tail].
 - eapply SourcePromiseQueryProgram.read_table;[exact H|apply IHRun;exact Tail].
 - eapply SourcePromiseQueryProgram.progress;[exact H|apply IHRun;exact Tail].
Qed.
Theorem finished program states events result out:
 Prefix program states events(SourcePromiseQueryProgram.ret A result)out->
 SourcePromiseQueryProgram.Runs hash base below A program states events result out.
Proof.
 intro Run;rewrite<-(app_nil_r events).
 eapply continued;[exact Run|constructor].
Qed.
Theorem advanced program states events residual mid out:
 Prefix program states events residual mid->SourcePromiseArrayHistory.Step SourceDeferredPromiseLookup.Slot mid out->
 Prefix program states events residual out.
Proof.
 intros Before Step;rewrite<-(app_nil_r events).
 eapply append;[exact Before|eapply progress;[exact Step|constructor]].
Qed.
Theorem later program states events residual mid out:
 Prefix program states events residual mid->SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 Prefix program states events residual out.
Proof.
 intros Before Steps;revert Before;induction Steps;intro Before.
 - exact Before.
 - apply IHSteps;eapply advanced;[exact Before|exact H].
Qed.
Theorem history program states events residual out:Prefix program states events residual out->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out.
Proof.
 intro Run;induction Run.
 - constructor.
 - exact IHRun.
 - exact IHRun.
 - eapply SourcePromiseArrayHistory.more;[exact H|exact IHRun].
Qed.
End Program.
End SourcePromiseQueryPrefix.
