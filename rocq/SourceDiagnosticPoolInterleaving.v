(** Actual checkOne value operations with full errors: claim, limit read,
    fresh check, minimum update, and worker-local publication. Clocks,
    heartbeat locking and IO failures are subsequent observable refinements. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne CachedPoolInterleaving
 CachedPoolResults ExportRoundsSet SourceDiagnosticFailure SourceDiagnosticPoolResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolInterleaving.
Module F:=SourceDiagnosticFailure.
Module R:=SourceDiagnosticPoolResults.
Module Old:=CachedPoolInterleaving.
Inductive Phase:=Idle|Claimed(k:nat)|Read(k observed:nat)
 |Computed(k observed:nat)(result:F.Result nat)
 |Published(k observed:nat)(result:F.Result nat)|Done.
Record Worker:=mkWorker{remaining:nat;phase:Phase;claims:list(nat*nat);rows:list(nat*F.Result nat)}.
Record State:=mkState{cursor:nat;limit:nat;workers:list Worker}.
Definition initial count n:=mkState 0 n(repeat(mkWorker(S n)Idle[][])count).
Definition update s w next:=mkState(cursor s)(limit s)(ExportRoundsSet.set Worker(workers s)w next).
Definition done t:=match phase t with Done=>true|_=>false end.
Definition finished s:=forallb done(workers s).
Definition groups s:=rev(map rows(workers s)).
Definition bad A(r:F.Result A):=match r with inl _=>true|inr _=>false end.
Definition lowered k limit r:=if bad nat r then Nat.min limit k else limit.
Definition eraseRows:=map(fun pair:nat*F.Result nat=>(fst pair,F.eraseResult(snd pair))).
Definition erasePhase p:=match p with
 |Idle=>Old.Idle|Claimed k=>Old.Claimed k|Read k n=>Old.Read k n
 |Computed k n r=>Old.Computed k n(F.eraseResult r)
 |Published k n r=>Old.Published k n(F.eraseResult r)|Done=>Old.Done end.
Definition eraseWorker t:=Old.mkWorker(remaining t)(erasePhase(phase t))(claims t)(eraseRows(rows t)).
Definition erase s:=Old.mkState(cursor s)(limit s)(map eraseWorker(workers s)).
Section Program.
Variables(core:SourceIndex.Indexed->SourceDiagnosticCore.SourceDiagnosticCore.CoreFns)
 (fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition tick w s:option State:=match nth_error(workers s)w with
 |None=>None|Some t=>match phase t with
 |Done=>None
 |Idle=>match remaining t with
   |0=>Some(update s w(mkWorker 0 Done(claims t)(rows t)))
   |S fuel=>let k:=cursor s in
     let next:=match nth_error pcs k with
       |None=>mkWorker fuel Done(claims t++[(k,0)])(rows t)
       |Some _=>mkWorker fuel(Claimed k)(claims t)(rows t)end in
     Some(mkState(S k)(limit s)(ExportRoundsSet.set Worker(workers s)w next))end
 |Claimed k=>Some(update s w(mkWorker(remaining t)(Read k(limit s))(claims t)(rows t)))
 |Read k observed=>match nth_error pcs k with
   |None=>None|Some pc=>if k<?observed then Some(update s w
     (mkWorker(remaining t)(Computed k observed(R.worker core fe k pc))(claims t)(rows t)))
     else Some(update s w(mkWorker(remaining t)Idle(claims t++[(k,observed)])(rows t)))end
 |Computed k observed r=>Some(mkState(cursor s)(lowered k(limit s)r)
   (ExportRoundsSet.set Worker(workers s)w(mkWorker(remaining t)(Published k observed r)(claims t)(rows t))))
 |Published k observed r=>Some(update s w(mkWorker(remaining t)Idle
   (claims t++[(k,observed)])(rows t++[(k,r)])))end end.
Inductive Runs:State->State->Prop:=
 |refl:forall s,Runs s s
 |step:forall s mid out w,tick w s=Some mid->Runs mid out->Runs s out.
End Program.
Theorem erase_initial count n:erase(initial count n)=Old.initial count n.
Proof.
 unfold erase,initial,Old.initial;cbn[cursor limit workers];f_equal.
 induction count;cbn[map repeat];f_equal;assumption.
Qed.
Theorem erase_update s w t:erase(update s w t)=Old.update(erase s)w(eraseWorker t).
Proof. unfold erase,update,Old.update;cbn[cursor limit workers Old.cursor Old.limit Old.workers];rewrite CachedPoolResults.set_map;reflexivity. Qed.
Theorem lowered_erasure k n r:lowered k n r=CachedPoolOne.lowered k n(F.eraseResult r).
Proof. destruct r;reflexivity. Qed.
End SourceDiagnosticPoolInterleaving.
Print Assumptions SourceDiagnosticPoolInterleaving.erase_initial.
