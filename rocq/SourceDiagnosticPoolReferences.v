(** checkWorker/checkOne with references expanded into the pinned value-level
    get/take/put protocol. Full source diagnostic payloads are retained. The two shadow words are ghost state for projection:
    no worker control decision reads them. Native pointer/RC/atomic execution,
    task startup/join and telemetry are separate refinement boundaries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne CachedPoolInterleaving
 SourceRefProtocol SourceRefHistory SourceRefCalls ExportRoundsSet CachedPoolResults
 SourceDiagnosticCore SourceDiagnosticFailure SourceDiagnosticPoolResults SourceDiagnosticPoolInterleaving.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferences.
Module R:=SourceRefProtocol.
Module H:=SourceRefHistory.
Module C:=SourceRefCalls.
Module P:=SourceDiagnosticPoolInterleaving.
Inductive Control:=Plain(p:P.Phase)|Claiming|Reading(k:nat)|Lowering(k observed:nat)(r:SourceDiagnosticFailure.Result nat).
Record Worker:=mkWorker{remaining:nat;control:Control;claims:list(nat*nat);rows:list(nat*SourceDiagnosticFailure.Result nat)}.
Record State:=mkState{cursorShadow:nat;limitShadow:nat;nextRef:R.State;limitRef:R.State;workers:list Worker}.
Definition initial count n:=mkState 0 n(R.initial 0)(R.initial n)(repeat(mkWorker(S n)(Plain P.Idle)[][])count).
Definition update s w next:=mkState(cursorShadow s)(limitShadow s)(nextRef s)(limitRef s)
 (ExportRoundsSet.set Worker(workers s)w next).
Definition after value event:=match event with R.Modify _ _ _ next=>next|_=>value end.
Definition withNext s ref event ts:=mkState(after(cursorShadow s)event)(limitShadow s)ref(limitRef s)ts.
Definition withLimit s ref event ts:=mkState(cursorShadow s)(after(limitShadow s)event)(nextRef s)ref ts.
Definition projectWorker t:=P.mkWorker(remaining t)
 (match control t with Plain p=>p|Claiming=>P.Idle|Reading k=>P.Claimed k|Lowering k obs r=>P.Computed k obs r end)
 (claims t)(rows t).
Definition project s:=P.mkState(cursorShadow s)(limitShadow s)(map projectWorker(workers s)).
Definition done t:=match control t with Plain P.Done=>true|_=>false end.
Definition finished s:=forallb done(workers s).
Definition groups s:=rev(map rows(workers s)).
Section Program.
Variables(core:SourceIndex.Indexed->SourceDiagnosticCore.CoreFns)(fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition tick w s:option State:=match nth_error(workers s)w with
 |None=>None
 |Some t=>match control t with
 |Plain p=>match p with
   |P.Done=>None
   |P.Idle=>match remaining t with
     |0=>Some(update s w(mkWorker 0(Plain P.Done)(claims t)(rows t)))
     |S _=>match H.invoke w H.claim(nextRef s)with None=>None|Some ref=>
       Some(withNext s ref R.Silent(ExportRoundsSet.set Worker(workers s)w
         (mkWorker(remaining t)Claiming(claims t)(rows t))))end end
   |P.Claimed k=>match H.invoke w H.Get(limitRef s)with None=>None|Some ref=>
       Some(withLimit s ref R.Silent(ExportRoundsSet.set Worker(workers s)w
         (mkWorker(remaining t)(Reading k)(claims t)(rows t))))end
   |P.Read k observed=>match nth_error pcs k with None=>None|Some pc=>
       if k<?observed then Some(update s w(mkWorker(remaining t)
         (Plain(P.Computed k observed(SourceDiagnosticPoolResults.worker core fe k pc)))(claims t)(rows t)))
       else Some(update s w(mkWorker(remaining t)(Plain P.Idle)(claims t++[(k,observed)])(rows t)))end
   |P.Computed k observed r=>if P.bad nat r then
       match H.invoke w(H.lower k)(limitRef s)with None=>None|Some ref=>
       Some(withLimit s ref R.Silent(ExportRoundsSet.set Worker(workers s)w
         (mkWorker(remaining t)(Lowering k observed r)(claims t)(rows t))))end
       else Some(update s w(mkWorker(remaining t)(Plain(P.Published k observed r))(claims t)(rows t)))
   |P.Published k observed r=>Some(update s w(mkWorker(remaining t)(Plain P.Idle)
       (claims t++[(k,observed)])(rows t++[(k,r)])))end
 |Claiming=>match R.tick w(nextRef s)with None=>None|Some(ref,event)=>
     let ts:=match C.response event with None=>workers s|Some k=>
       let next:=match nth_error pcs k with
         |None=>mkWorker(Nat.pred(remaining t))(Plain P.Done)(claims t++[(k,0)])(rows t)
         |Some _=>mkWorker(Nat.pred(remaining t))(Plain(P.Claimed k))(claims t)(rows t)end in
       ExportRoundsSet.set Worker(workers s)w next end in Some(withNext s ref event ts)end
 |Reading k=>match R.tick w(limitRef s)with None=>None|Some(ref,event)=>
     let ts:=match C.response event with None=>workers s|Some observed=>
       ExportRoundsSet.set Worker(workers s)w(mkWorker(remaining t)(Plain(P.Read k observed))(claims t)(rows t))end in
     Some(withLimit s ref event ts)end
 |Lowering k observed r=>match R.tick w(limitRef s)with None=>None|Some(ref,event)=>
     let ts:=match C.response event with None=>workers s|Some _=>
       ExportRoundsSet.set Worker(workers s)w(mkWorker(remaining t)(Plain(P.Published k observed r))(claims t)(rows t))end in
     Some(withLimit s ref event ts)end end end.
Inductive Runs:State->State->Prop:=
 |refl:forall s,Runs s s
 |step:forall s mid out w,tick w s=Some mid->Runs mid out->Runs s out.
End Program.
Definition Quiet p:=p=R.Idle \/ exists v,p=R.Returned v.
Definition NextCall t p:=match control t with Claiming=>C.Active H.claim p|_=>Quiet p end.
Definition LimitCall t p:=match control t with Reading _=>C.Active H.Get p|Lowering k _ _=>C.Active(H.lower k)p|_=>Quiet p end.
Definition ControlOk t:=match control t with Claiming=>0<remaining t|Lowering _ _ r=>P.bad nat r=true|_=>True end.
Definition Linked s w t:=NextCall t(R.threads(nextRef s)w) /\ LimitCall t(R.threads(limitRef s)w) /\ ControlOk t.
Definition Good s:=R.Good(cursorShadow s)(nextRef s) /\ R.Good(limitShadow s)(limitRef s) /\
 forall w t,nth_error(workers s)w=Some t->Linked s w t.
Lemma project_initial count n:project(initial count n)=P.initial count n.
Proof.
 unfold project,initial,P.initial;cbn[cursorShadow limitShadow workers];f_equal.
 induction count;cbn[map repeat];f_equal;assumption.
Qed.
Lemma project_update s w t:project(update s w t)=P.update(project s)w(projectWorker t).
Proof.
 unfold project,update,P.update;cbn[cursorShadow limitShadow workers P.cursor P.limit P.workers].
 rewrite CachedPoolResults.set_map;reflexivity.
Qed.
Lemma project_at s w t:nth_error(workers s)w=Some t->nth_error(P.workers(project s))w=Some(projectWorker t).
Proof. intro At;unfold project;cbn[P.workers];rewrite nth_error_map,At;reflexivity. Qed.
End SourceDiagnosticPoolReferences.
Print Assumptions SourceDiagnosticPoolReferences.project_initial.
