(** Normal-return pool value execution: actual finite workers, source reverse
    wait-result accumulation, indexed merge and ordered result collection.
    Claims/limit reads are observations; native atomicity and task failures
    remain outside this finite normal-return relation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedPending CachedPoolWorker CachedPoolResults CachedPoolRawEvidence.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolExecution.
Fixpoint gather mode fe pcs streams acc:=match streams with
 |[]=>Some acc|claims::rest=>match CachedPoolWorker.run mode fe pcs(S(length pcs))claims[]with
   |None=>None|Some rows=>gather mode fe pcs rest(rows::acc)end end.
Definition run mode fe pcs streams:=match gather mode fe pcs streams[]with
 |None=>None|Some groups=>Some(CachedPending.collect pcs(CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))groups)0)end.
Theorem gathered mode fe pcs streams:forall acc groups,Forall(CachedPoolWorker.Good mode fe pcs)acc->
 gather mode fe pcs streams acc=Some groups->Forall(CachedPoolWorker.Good mode fe pcs)groups.
Proof.
 induction streams as[|claims streams IH];intros acc groups Before Run;cbn[gather]in Run.
 - injection Run;intro;subst;exact Before.
 - destruct(CachedPoolWorker.run mode fe pcs(S(length pcs))claims[])as[rows|]eqn:Worker;[|discriminate].
   apply IH with(acc:=rows::acc);[constructor;[apply CachedPoolWorker.initial with(claims:=claims);exact Worker|exact Before]|exact Run].
Qed.
Theorem accepted mode fe pcs streams:run mode fe pcs streams=Some(inr tt)->CachedPending.walk mode fe pcs=inr tt.
Proof.
 unfold run;destruct(gather mode fe pcs streams[])as[groups|]eqn:Gather;[|discriminate].
 intro Accepted;injection Accepted as Collected;apply CachedPoolRawEvidence.accepted with(groups:=groups);[|exact Collected].
 apply gathered with(streams:=streams)(acc:=[]);[constructor|exact Gather].
Qed.
End CachedPoolExecution.
Print Assumptions CachedPoolExecution.accepted.
