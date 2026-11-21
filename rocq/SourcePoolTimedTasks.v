(** checkPool with --progress=0: clocks and worker-local WStats interleaved
    with actual source reference and task steps. Each attempted check reads
    its start clock before computation and its end clock before publication;
    skipped records read neither. No native scheduling refinement is claimed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving
 SourceDiagnosticFailure SourceStats SourceIOEffects ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedTasks.
Module T:=SourceDiagnosticPoolTasks.
Module R:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module S:=SourceStats.
Inductive Timing:=Fresh|Started(k ts:nat)|Measured(k ts te:nat).
Record Worker:=mkWorker{timing:Timing;stats:S.WStats}.
Inductive Phase:=Before|Running(tStart:nat)|Ended(tStart tEnd:nat).
Record State:=mkState{tasks:T.State;locals:list Worker;phase:Phase}.
Definition initial count n:=mkState(T.initial count n)(repeat(mkWorker Fresh S.empty)count)Before.
Definition withTasks s t:=mkState t(locals s)(phase s).
Definition withLocal s w worker:=mkState(tasks s)(ExportRoundsSet.set Worker(locals s)w worker)(phase s).
Definition beforeClock w now s:option State:=
 if w<?T.spawned(tasks s)then
 match nth_error(R.workers(T.pool(tasks s)))w,nth_error(locals s)w with
 |Some t,Some worker=>match R.control t,timing worker with
   |R.Plain(P.Read k observed),Fresh=>if k<?observed then
     Some(withLocal s w(mkWorker(Started k now)(stats worker)))else None
   |_,_=>None end
 |_,_=>None end else None.
Definition afterClock w now s:option State:=
 match nth_error(R.workers(T.pool(tasks s)))w,nth_error(locals s)w with
 |Some t,Some worker=>match R.control t,timing worker with
   |R.Plain(P.Computed k _ _),Started j ts=>if k=?j then
     Some(withLocal s w(mkWorker(Measured k ts now)(stats worker)))else None
   |_,_=>None end
 |_,_=>None end.
Definition allowed control time:=match control,time with
 |R.Plain(P.Read k observed),Started j _=>(k<?observed)&&(k=?j)
 |R.Plain(P.Read k observed),Fresh=>negb(k<?observed)
 |R.Plain(P.Computed k _ _),Measured j _ _=>k=?j
 |R.Lowering k _ _,Measured j _ _=>k=?j
 |R.Plain(P.Published k _ _),Measured j _ _=>k=?j
 |R.Plain(P.Idle),Fresh|R.Plain(P.Claimed _),Fresh|R.Plain(P.Done),Fresh
 |R.Claiming,Fresh|R.Reading _,Fresh=>true
 |_,_=>false end.
Definition account control worker:=match control,timing worker with
 |R.Plain(P.Published k _ _),Measured _ ts te=>mkWorker Fresh(S.add(stats worker)k ts te)
 |_,_=>worker end.
Definition advance core fe pcs w s:option State:=
 match nth_error(R.workers(T.pool(tasks s)))w,nth_error(locals s)w with
 |Some t,Some worker=>if allowed(R.control t)(timing worker)then
   option_map(fun out=>mkState out(ExportRoundsSet.set Worker(locals s)w(account(R.control t)worker))(phase s))
   (T.advance core fe pcs w(tasks s))else None
 |_,_=>None end.
Definition fresh worker:=match timing worker with Fresh=>true|_=>false end.
Inductive Action:=Start(now:nat)|Spawn|Wait|Advance(w:nat)|BeforeCheck(w now:nat)|AfterCheck(w now:nat)|End(now:nat).
Definition step core fe pcs action s:option State:=match phase s,action with
 |Before,Start now=>Some(mkState(tasks s)(locals s)(Running now))
 |Running _,Spawn=>option_map(withTasks s)(T.spawn(tasks s))
 |Running _,Wait=>option_map(withTasks s)(T.wait(tasks s))
 |Running _,Advance w=>advance core fe pcs w s
 |Running _,BeforeCheck w now=>beforeClock w now s
 |Running _,AfterCheck w now=>afterClock w now s
 |Running tStart,End now=>match T.finish pcs(tasks s)with
   |Some _=>if forallb fresh(locals s)then Some(mkState(tasks s)(locals s)(Ended tStart now))else None
   |None=>None end
 |_,_=>None end.
Definition events action:SourceIOEffects.Trace:=match action with
 |Start now|BeforeCheck _ now|AfterCheck _ now|End now=>
   [SourceIOEffects.Response SourceIOEffects.MonoNanos(inr now)]
 |_=>[]end.
Inductive Runs core fe pcs:State->SourceIOEffects.Trace->State->Prop:=
 |refl:forall s,Runs core fe pcs s[]s
 |more:forall s mid out action trace,step core fe pcs action s=Some mid->
   Runs core fe pcs mid trace out->Runs core fe pcs s(events action++trace)out.
Definition finish pcs s:=match phase s with
 |Ended tStart tEnd=>option_map(fun result=>(
   S.mkPoolRep(ScanTypes.ScanTypes.bytes("check pool"%string))(List.length(locals s))None tStart tEnd(map stats(locals s)),result))
   (T.finish pcs(tasks s))
 |_=>None end.
End SourcePoolTimedTasks.
