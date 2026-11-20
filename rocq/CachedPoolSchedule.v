(** Finite value-level projection of the source phase-B workers sharing
    an atomic claim counter and a failure limit. Claim, limit read, and
    pure check/completion are separate transitions, so another worker
    may lower the limit between a read and its check's completion.
    The final minimum update uses the current shared limit. IO exceptions,
    clocks and native atomic/runtime refinement are separate boundaries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolSchedule.
Inductive Phase:=Idle|Claimed(k:nat)|Read(k observed:nat)|Done.
Record Worker:=mkWorker{remaining:nat;phase:Phase;claims:list(nat*nat);rows:list(nat*CachedPending.Result nat)}.
Record State:=mkState{cursor:nat;limit:nat;workers:list Worker}.
Definition initial count n:=mkState 0 n(repeat(mkWorker(S n)Idle[][])count).
Definition update s w next:=mkState(cursor s)(limit s)(ExportRoundsSet.set Worker(workers s)w next).
Definition done(t:Worker):=match phase t with Done=>true|_=>false end.
Definition finished s:=forallb done(workers s).
Definition streams s:=map claims(workers s).
Definition groups s:=rev(map rows(workers s)).
Section Program.
Variables(mode:CheckMode)(fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending).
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
     |Some pc=>let checked:=CachedPending.worker mode fe k pc in
       let nextRows:=fst(CachedPoolOne.raw mode fe k pc observed(rows t))in
       let nextLimit:=if(k<?observed)&&CachedPoolOne.bad nat checked then Nat.min(limit s)k else limit s in
       Some(mkState(cursor s)nextLimit(ExportRoundsSet.set Worker(workers s)w
        (mkWorker(remaining t)Idle(claims t++[(k,observed)])nextRows)))end
   end end.
Inductive Runs:State->State->Prop:=
 |refl:forall s,Runs s s
 |step:forall s mid out w,tick w s=Some mid->Runs mid out->Runs s out.
End Program.
Lemma worker_at s w t next:nth_error(workers s)w=Some t->
 nth_error(workers(update s w next))w=Some next.
Proof.
 intro At;unfold update;cbn[workers];rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 assert(Inside:w<length(workers s))by(apply nth_error_Some;rewrite At;discriminate).
 apply Nat.ltb_lt in Inside;rewrite Inside;reflexivity.
Qed.
Lemma other s w next k:k<>w->nth_error(workers(update s w next))k=nth_error(workers s)k.
Proof.
 intro Different;unfold update;cbn[workers];rewrite ExportRoundsSet.lookup.
 apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
Qed.
End CachedPoolSchedule.
Print Assumptions CachedPoolSchedule.worker_at.
