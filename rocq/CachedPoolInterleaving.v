(** Refine checkOne's pure result, shared minimum update, and worker-local
    array append into separate interleavable operations. This is a source
    effect model; native IO primitives and telemetry exceptions are not
    asserted to implement it by this module. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne
 CachedPoolSchedule CachedPoolResults ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleaving.
Inductive Phase:=Idle|Claimed(k:nat)|Read(k observed:nat)
 |Computed(k observed:nat)(result:CachedPending.Result nat)
 |Published(k observed:nat)(result:CachedPending.Result nat)|Done.
Record Worker:=mkWorker{remaining:nat;phase:Phase;claims:list(nat*nat);rows:list(nat*CachedPending.Result nat)}.
Record State:=mkState{cursor:nat;limit:nat;workers:list Worker}.
Definition initial count n:=mkState 0 n(repeat(mkWorker(S n)Idle[][])count).
Definition update s w next:=mkState(cursor s)(limit s)(ExportRoundsSet.set Worker(workers s)w next).
Definition done t:=match phase t with Done=>true|_=>false end.
Definition finished s:=forallb done(workers s).
Definition groups s:=rev(map rows(workers s)).
Definition projectWorker t:CachedPoolSchedule.Worker:=
 match phase t with
 |Published k observed r=>CachedPoolSchedule.mkWorker(remaining t)CachedPoolSchedule.Idle
   (claims t++[(k,observed)])(rows t++[(k,r)])
 |other=>let p:=match other with
   |Idle=>CachedPoolSchedule.Idle|Claimed k=>CachedPoolSchedule.Claimed k
   |Read k observed|Computed k observed _=>CachedPoolSchedule.Read k observed
   |Published _ _ _|Done=>CachedPoolSchedule.Done end in
   CachedPoolSchedule.mkWorker(remaining t)p(claims t)(rows t)end.
Definition project s:=CachedPoolSchedule.mkState(cursor s)(limit s)(map projectWorker(workers s)).
Section Program.
Variables(mode:CheckMode)(fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition validWorker t:=match phase t with
 |Computed k observed r|Published k observed r=>exists pc,
   nth_error pcs k=Some pc /\ (k<?observed)=true /\ r=CachedPending.worker mode fe k pc
 |_=>True end.
Definition valid s:=Forall validWorker(workers s).
Definition tick w s:option State:=match nth_error(workers s)w with
 |None=>None
 |Some t=>match phase t with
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
   |None=>None
   |Some pc=>if k<?observed then Some(update s w
     (mkWorker(remaining t)(Computed k observed(CachedPending.worker mode fe k pc))(claims t)(rows t)))
     else Some(update s w(mkWorker(remaining t)Idle(claims t++[(k,observed)])(rows t)))end
 |Computed k observed r=>Some(mkState(cursor s)(CachedPoolOne.lowered k(limit s)r)
   (ExportRoundsSet.set Worker(workers s)w(mkWorker(remaining t)(Published k observed r)(claims t)(rows t))))
 |Published k observed r=>Some(update s w(mkWorker(remaining t)Idle
   (claims t++[(k,observed)])(rows t++[(k,r)])))end end.
Inductive Runs:State->State->Prop:=
 |refl:forall s,Runs s s
 |step:forall s mid out w,tick w s=Some mid->Runs mid out->Runs s out.
End Program.
Lemma project_initial count n:project(initial count n)=CachedPoolSchedule.initial count n.
Proof.
 unfold project,initial,CachedPoolSchedule.initial;cbn[cursor limit workers];f_equal.
 induction count;cbn[map repeat];f_equal;assumption.
Qed.
Lemma project_update s w t:project(update s w t)=CachedPoolSchedule.update(project s)w(projectWorker t).
Proof. unfold project,update,CachedPoolSchedule.update;cbn[cursor limit workers CachedPoolSchedule.cursor CachedPoolSchedule.limit CachedPoolSchedule.workers];rewrite CachedPoolResults.set_map;reflexivity. Qed.
Lemma project_at s w t:nth_error(workers s)w=Some t->
 nth_error(CachedPoolSchedule.workers(project s))w=Some(projectWorker t).
Proof. intro At;unfold project;cbn[CachedPoolSchedule.workers];rewrite nth_error_map,At;reflexivity. Qed.
End CachedPoolInterleaving.
Print Assumptions CachedPoolInterleaving.project_initial.
