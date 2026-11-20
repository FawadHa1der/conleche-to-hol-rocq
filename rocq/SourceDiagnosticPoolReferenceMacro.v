(** Construct a schedule that completes each reference call before choosing
    the next source worker operation. The call executor itself performs the
    concrete take/duplicate/put transitions. Shadows remain projection-only. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne SourceDiagnosticPoolReferences
 SourceRefProtocol SourceRefHistory SourceRefAtomic ExportRoundsSet SourceDiagnosticCore SourceDiagnosticPoolResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceMacro.
Import SourceDiagnosticPoolReferences.
Module A:=SourceRefAtomic.
Section Program.
Variables(core:SourceIndex.Indexed->SourceDiagnosticCore.CoreFns)(fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition tick w s:option State:=match nth_error(workers s)w with
 |None=>None
 |Some t=>match control t with
 |Plain p=>match p with
   |P.Done=>None
   |P.Idle=>match remaining t with
     |0=>Some(update s w(mkWorker 0(Plain P.Done)(claims t)(rows t)))
     |S fuel=>match A.run w H.claim(nextRef s)with None=>None|Some(ref,k)=>
       let next:=match nth_error pcs k with
         |None=>mkWorker fuel(Plain P.Done)(claims t++[(k,0)])(rows t)
         |Some _=>mkWorker fuel(Plain(P.Claimed k))(claims t)(rows t)end in
       Some(withNext s ref(R.Modify w k k(S k))(ExportRoundsSet.set Worker(workers s)w next))end end
   |P.Claimed k=>match A.run w H.Get(limitRef s)with None=>None|Some(ref,observed)=>
       Some(withLimit s ref(R.Read w observed)(ExportRoundsSet.set Worker(workers s)w
         (mkWorker(remaining t)(Plain(P.Read k observed))(claims t)(rows t))))end
   |P.Read k observed=>match nth_error pcs k with None=>None|Some pc=>
       if k<?observed then Some(update s w(mkWorker(remaining t)
         (Plain(P.Computed k observed(SourceDiagnosticPoolResults.worker core fe k pc)))(claims t)(rows t)))
       else Some(update s w(mkWorker(remaining t)(Plain P.Idle)(claims t++[(k,observed)])(rows t)))end
   |P.Computed k observed r=>if P.bad nat r then
       match A.run w(H.lower k)(limitRef s)with None=>None|Some(ref,_)=>
       Some(withLimit s ref(R.Modify w(limitShadow s)0(Nat.min(limitShadow s)k))
         (ExportRoundsSet.set Worker(workers s)w
           (mkWorker(remaining t)(Plain(P.Published k observed r))(claims t)(rows t))))end
       else Some(update s w(mkWorker(remaining t)(Plain(P.Published k observed r))(claims t)(rows t)))
   |P.Published k observed r=>Some(update s w(mkWorker(remaining t)(Plain P.Idle)
       (claims t++[(k,observed)])(rows t++[(k,r)])))end
 |_=>None end end.
End Program.
End SourceDiagnosticPoolReferenceMacro.
