(** Normal value-control of checkPool's dedicated task creation and ordered
    IO.wait loop. Handles identify the actually spawned worker; wait reads
    only its completed stored result. Runtime IO failures are a separate
    outcome, never silently treated as a successful wait here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending SourceDiagnosticPoolReferences CachedPoolResults SourceDiagnosticFailure SourceDiagnosticPoolResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTasks.
Module P:=SourceDiagnosticPoolReferences.
Definition Rows:=list(nat*SourceDiagnosticFailure.Result nat).
Record State:=mkState{pool:P.State;spawned:nat;waiting:bool;joined:nat;gathered:list Rows}.
Definition initial count n:=mkState(P.initial count n)0 false 0[].
Definition withPool s p:=mkState p(spawned s)(waiting s)(joined s)(gathered s).
Definition spawn s:option State:=if waiting s then None else
 if spawned s<?length(P.workers(pool s)) then Some(mkState(pool s)(S(spawned s))false(joined s)(gathered s))
 else Some(mkState(pool s)(spawned s)true(joined s)(gathered s)).
Definition wait s:option State:=if waiting s then match nth_error(P.workers(pool s))(joined s)with
 |Some t=>if P.done t then Some(mkState(pool s)(spawned s)true(S(joined s))(P.rows t::gathered s))else None
 |None=>None end else None.
Definition advance mode fe pcs w s:option State:=if w<?spawned s then
 option_map(withPool s)(P.tick mode fe pcs w(pool s))else None.
Inductive Action:=Spawn|Wait|Advance(w:nat).
Definition step mode fe pcs action:=match action with Spawn=>spawn|Wait=>wait|Advance w=>advance mode fe pcs w end.
Inductive Runs mode fe pcs:State->State->Prop:=
 |refl:forall s,Runs mode fe pcs s s
 |more:forall s mid out action,step mode fe pcs action s=Some mid->Runs mode fe pcs mid out->Runs mode fe pcs s out.
Definition finish pcs s:option(SourceDiagnosticFailure.Result unit):=if waiting s&&(joined s=?length(P.workers(pool s)))then
 Some(SourceDiagnosticPoolResults.collect pcs(CachedPoolResults.merge(SourceDiagnosticFailure.Result nat)(repeat None(length pcs))(gathered s))0)
 else None.
Definition Good s:=spawned s<=length(P.workers(pool s)) /\
 (waiting s=true->spawned s=length(P.workers(pool s))) /\ joined s<=spawned s /\
 (waiting s=false->joined s=0) /\
 (forall j t,j<joined s->nth_error(P.workers(pool s))j=Some t->P.done t=true) /\
 gathered s=rev(map P.rows(firstn(joined s)(P.workers(pool s)))).
End SourceDiagnosticPoolTasks.
