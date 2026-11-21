(** Expand lean_st_ref_swap's load/compare_exchange_strong loop on
    abstract pointer tokens. A failed compare retries; a successful one
    refines exactly one occupied-cell swap. Object interpretation and
    native memory ownership are separate from this control refinement. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefSwapCAS.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Replies.
Context(R:Type).
Record State:=mkState{base:P.State nat R;loaded:nat->option(option nat)}.
Definition remember(cache:nat->option(option nat))w(value:option(option nat)):=fun j=>if j=?w then value else cache j.
Definition initial pointer:=mkState(P.initial pointer)(fun _=>None).
Definition invoke w op s:=match H.invoke nat R w op(base s)with
 |None=>None|Some out=>Some(mkState out(remember(loaded s)w None))end.
Definition tick w s:option(State*P.Event nat R):=
 match P.threads(base s)w with
 |P.WaitingSwap next=>match loaded s w with
   |None=>Some(mkState(base s)(remember(loaded s)w(Some(P.cell(base s)))),P.Silent)
   |Some None=>Some(mkState(base s)(remember(loaded s)w None),P.Silent)
   |Some(Some expected)=>match P.cell(base s)with
     |Some actual=>if actual=?expected then
       Some(mkState(P.mkState(Some next)(P.replace(P.threads(base s))w(P.Returned(inl actual))))
         (remember(loaded s)w None),P.Swapped w actual next)
       else Some(mkState(base s)(remember(loaded s)w None),P.Silent)
     |None=>Some(mkState(base s)(remember(loaded s)w None),P.Silent)end end
 |_=>match P.tick w(base s)with
   |None=>None|Some(out,event)=>Some(mkState out(remember(loaded s)w None),event)end end.
Theorem refinement s w out event:tick w s=Some(out,event)->
 (base out=base s /\ event=P.Silent) \/ P.tick w(base s)=Some(base out,event).
Proof.
 unfold tick;destruct(P.threads(base s)w)as[| |f|v dup|f v|answer|next]eqn:Thread.
 all:try(destruct(P.tick w(base s))as[[mid emitted]|]eqn:Tick;[intro Run;inversion Run;subst;right;reflexivity|discriminate]).
 destruct(loaded s w)as[[expected|]|]eqn:Loaded.
 - destruct(P.cell(base s))as[actual|]eqn:Cell.
   + destruct(actual=?expected)eqn:Equal;intro Run;inversion Run;subst out event.
     * right;unfold P.tick;rewrite Thread,Cell;reflexivity.
     * left;split;reflexivity.
   + intro Run;inversion Run;subst out event;left;split;reflexivity.
 - intro Run;inversion Run;subst out event;left;split;reflexivity.
 - intro Run;inversion Run;subst out event;left;split;reflexivity.
Qed.
Theorem tick_good value s w out event:P.Good value(base s)->tick w s=Some(out,event)->
 exists next,P.Observe value event next /\ P.Good next(base out).
Proof.
 intros Good Run;destruct(refinement s w out event Run)as[[Same Silent]|Atomic].
 - subst event;rewrite Same;exists value;split;[reflexivity|exact Good].
 - eapply P.refinement;[exact Good|exact Atomic].
Qed.
Inductive Runs:State->list(P.Event nat R)->State->Prop:=
 |refl:forall s,Runs s[]s
 |call:forall s w op mid events out,invoke w op s=Some mid->Runs mid events out->Runs s(P.Silent::events)out
 |more:forall s w event mid events out,tick w s=Some(mid,event)->Runs mid events out->Runs s(event::events)out.
Theorem history value s events out:Runs s events out->P.Good value(base s)->
 exists next,H.Observations nat R value events next /\ P.Good next(base out).
Proof.
 intro Run;revert value;induction Run as[s|s w op mid events out Call Rest IH|s w event mid events out Tick Rest IH];intros value Good.
 - exists value;split;[constructor|exact Good].
 - unfold invoke in Call;destruct(H.invoke nat R w op(base s))as[next|]eqn:Inv;[|discriminate].
   inversion Call;subst mid;destruct(IH value(H.invoke_valid nat R value(base s)w op next Good Inv))as[last[Trace Valid]].
   exists last;split;[eapply H.observations_more;[reflexivity|exact Trace]|exact Valid].
 - destruct(tick_good value s w mid event Good Tick)as[next[Seen Valid]].
   destruct(IH next Valid)as[last[Trace Last]];exists last;split;[eapply H.observations_more;[exact Seen|exact Trace]|exact Last].
Qed.
End Replies.
End SourceTypedRefSwapCAS.
Print Assumptions SourceTypedRefSwapCAS.history.
