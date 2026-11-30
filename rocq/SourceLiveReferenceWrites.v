(** Literal Live.begin and Live.idle issue their optional scalar stores
    in source order. Their shared reference histories refine the existing
    live-report values, including cells temporarily held by report readers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceLiveReferenceArray SourcePoolLive.
Unset Implicit Arguments.
Module SourceLiveReferenceWrites.
Record State:=mkState{current:list SourceLiveReferenceArray.Ref;starts:list SourceLiveReferenceArray.Ref}.
Definition Model(values:SourcePoolLive.Live)s:=SourceLiveReferenceArray.Model(SourcePoolLive.current values)(current s) /\ SourceLiveReferenceArray.Model(SourcePoolLive.starts values)(starts s).
Definition Ready who s:=SourceLiveReferenceArray.Ready who(current s) /\ SourceLiveReferenceArray.Ready who(starts s).
Inductive Begin who worker key time:State->State->Prop:=
 |begun:forall s afterStart afterCurrent,
 SourceLiveReferenceArray.Write who worker time(starts s)afterStart->
 SourceLiveReferenceArray.Write who worker(S key)(current s)afterCurrent->
 Begin who worker key time s(mkState afterCurrent afterStart).
Inductive Idle who worker:State->State->Prop:=
 |idled:forall s afterCurrent,SourceLiveReferenceArray.Write who worker 0(current s)afterCurrent->Idle who worker s(mkState afterCurrent(starts s)).
Theorem begin_complete who worker key time values s:Model values s->Ready who s->exists out,
 Begin who worker key time s out /\ Model(SourcePoolLive.begin worker key time values)out /\ Ready who out.
Proof.
 intros[Current Starts][CurrentReady StartsReady].
 destruct(SourceLiveReferenceArray.complete who worker time _ _ Starts StartsReady)as(afterStart & First & NewStart & StartReady).
 destruct(SourceLiveReferenceArray.complete who worker(S key)_ _ Current CurrentReady)as(afterCurrent & Second & NewCurrent & CurReady).
 exists(mkState afterCurrent afterStart);split;[constructor;assumption|split;[split;assumption|split;assumption]].
Qed.
Theorem idle_complete who worker values s:Model values s->Ready who s->exists out,
 Idle who worker s out /\ Model(SourcePoolLive.idle worker values)out /\ Ready who out.
Proof.
 intros[Current Starts][CurrentReady StartsReady].
 destruct(SourceLiveReferenceArray.complete who worker 0 _ _ Current CurrentReady)as(afterCurrent & Write & NewCurrent & CurReady).
 exists(mkState afterCurrent(starts s));split;[constructor;exact Write|split;[split;assumption|split;assumption]].
Qed.
Theorem begin_size who worker key time s out:Begin who worker key time s out->
 length(current out)=length(current s) /\ length(starts out)=length(starts s).
Proof. intro Run;destruct Run;split;eapply SourceLiveReferenceArray.length_preserved;eassumption. Qed.
Theorem idle_size who worker s out:Idle who worker s out->
 length(current out)=length(current s) /\ length(starts out)=length(starts s).
Proof. intro Run;destruct Run;split;[eapply SourceLiveReferenceArray.length_preserved;exact H|reflexivity]. Qed.
End SourceLiveReferenceWrites.
Print Assumptions SourceLiveReferenceWrites.begin_complete.
Print Assumptions SourceLiveReferenceWrites.idle_complete.
