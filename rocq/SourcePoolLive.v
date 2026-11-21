(** Pinned Driver/Stats.Live: separate start/current cells and non-atomic
    report reads. A report may observe different instants for current and
    start; no coherent-snapshot hypothesis is imposed. Worker execution
    separately determines which begin/idle writes are performed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceStats ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolLive.
Module S:=SourceStats.
Record Live:=mkLive{current:list nat;starts:list nat}.
Definition initial workers:=mkLive(repeat 0 workers)(repeat 0 workers).
Definition start w t live:=mkLive(current live)(ExportRoundsSet.set nat(starts live)w t).
Definition active w k live:=mkLive(ExportRoundsSet.set nat(current live)w(S k))(starts live).
Definition idle w live:=mkLive(ExportRoundsSet.set nat(current live)w 0)(starts live).
Definition begin w k t live:=active w k(start w t live).
Record Summary:=mkSummary{busy:nat;oldest:option(nat*nat)}.
Definition empty:=mkSummary 0 None.
Definition add c t summary:=mkSummary(S(busy summary))
 (match oldest summary with None=>Some(t,c-1)|Some(t',k')=>if t<?t' then Some(t,c-1)else Some(t',k')end).
Inductive Observation:=Idle|Busy(c t:nat).
Definition observe(summary:Summary)(reading:Observation):=match reading with
 |Idle=>summary|Busy c t=>add c t summary end.
Definition summary readings:=fold_left observe readings empty.
Definition render now workers label summary:=match oldest summary with
 |None=>S.text(" busy=0/"%string)++S.digits workers
 |Some(t,k)=>S.text(" busy="%string)++S.digits(busy summary)++S.text("/"%string)++S.digits workers++
   S.text(", oldest "%string)++label k++S.text(" "%string)++S.nsSecs(now-Nat.min now t)end.
Record Reader:=mkReader{index:nat;pending:option nat;seen:Summary}.
Definition reader:=mkReader 0 None empty.
Inductive Event:=ReadCurrent(w value:nat)|ReadStart(w:nat)(value:option nat)
 |WriteStart(w value:nat)|WriteActive(w k:nat)|WriteIdle(w:nat).
Definition read now live cursor:option(Reader*Event*option Observation):=
 match pending cursor with
 |Some c=>let value:=nth_error(starts live)(index cursor)in
   let t:=match value with Some t=>t|None=>now end in
   Some(mkReader(S(index cursor))None(add c t(seen cursor)),ReadStart(index cursor)value,Some(Busy c t))
 |None=>match nth_error(current live)(index cursor)with
   |None=>None
   |Some c=>if 0<?c then Some(mkReader(index cursor)(Some c)(seen cursor),ReadCurrent(index cursor)c,None)
     else Some(mkReader(S(index cursor))None(seen cursor),ReadCurrent(index cursor)c,Some Idle)end end.
Inductive Action:=Read|Start(w t:nat)|Active(w k:nat)|IdleWorker(w:nat).
Definition step now action live cursor:option(Live*Reader*Event*option Observation):=match action with
 |Read=>option_map(fun '(next,event,reading)=>(live,next,event,reading))(read now live cursor)
 |Start w t=>Some(start w t live,cursor,WriteStart w t,None)
 |Active w k=>Some(active w k live,cursor,WriteActive w k,None)
 |IdleWorker w=>Some(idle w live,cursor,WriteIdle w,None)end.
Definition observed(reading:option Observation):=match reading with None=>[]|Some value=>[value]end.
Inductive Runs now:Live->Reader->list Event->list Observation->Live->Reader->Prop:=
 |refl:forall live cursor,Runs now live cursor[][]live cursor
 |more:forall live cursor mid next event reading out final action events readings,
   step now action live cursor=Some(mid,next,event,reading)->
   Runs now mid next events readings out final->
   Runs now live cursor(event::events)(observed reading++readings)out final.
Definition finished live cursor:=match pending cursor with Some _=>false|None=>List.length(current live)<=?index cursor end.
End SourcePoolLive.
