(** Recover task observations, selected worker statistics and exact report
    trace from execution of the literal deferred body. No supplied report
    correctness predicate is used. Actual task-result production and
    closure registration remain separate from these local trace facts. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceStats SourceParallelTaskEffects SourceParallelTaskReport.
Import ListNotations SourceParallelTaskEffects SourceParallelTaskReport.
Unset Implicit Arguments.
Module SourceParallelTaskReportFacts.
Theorem scan_exact tasks running stats trace result:
 Runs(scan tasks running stats)trace result->exists observed,
 map fst observed=tasks /\ trace=events observed /\
 result=(stats++workers observed,running+pending observed).
Proof.
 revert running stats trace result;induction tasks as[|task rest IH];intros running stats trace result Run.
 - cbn[scan]in Run;inversion Run;subst;exists[];cbn[map events workers pending];repeat split;[rewrite app_nil_r,Nat.add_0_r;reflexivity].
 - cbn[scan]in Run;destruct(finished_inv _ _ _ _ _ Run)as[done[tail[Trace Next]]].
   destruct done.
   + destruct(wait_inv _ _ _ _ _ Next)as[reply[suffix[Wait Rest]]].
     destruct(IH running(add stats reply)suffix result Rest)as[observed[Handles[Events Result]]].
     exists((task,Ended reply)::observed);split;[cbn[map fst];congruence|split;[cbn[events];congruence|]].
     rewrite Result;destruct reply as[error|worker];cbn[add workers pending];[reflexivity|].
     rewrite <-app_assoc;reflexivity.
   + destruct(IH(S running)stats tail result Next)as[observed[Handles[Events Result]]].
     exists((task,Running)::observed);split;[cbn[map fst];congruence|split;[cbn[events];congruence|]].
     rewrite Result;cbn[workers pending];f_equal;lia.
Qed.
Theorem report_exact jobs tStart tEnd tasks trace result:
 Runs(report jobs tStart tEnd tasks)trace result->exists observed own,
 map fst observed=tasks /\ trace=events observed++[SelfRead own] /\
 result=Some(SourceStats.mkPoolRep(name(pending observed))jobs
 (Some(SourceStats.text("the commit thread"%string)))tStart tEnd(workers observed++[own])).
Proof.
 intro Run;unfold report in Run.
 destruct(bind_inv _ _ _ _ _ _ Run)as[[stats running][first[last[Trace[Scan Self]]]]].
 destruct(scan_exact tasks 0[] first(stats,running)Scan)as[observed[Handles[Events Result]]].
 cbn[app Nat.add]in Result;inversion Result;subst stats running.
 destruct(self_inv _ _ _ _ Self)as[own[tail[Last Return]]];inversion Return;subst.
 exists observed,own;split;[reflexivity|split;[congruence|reflexivity]].
Qed.
Theorem drain_exact tasks trace result:Runs(drain tasks)trace result->exists replies,
 map fst replies=tasks /\ trace=map(fun pair=>Waited(fst pair)(snd pair))replies /\ result=tt.
Proof.
 revert trace result;induction tasks as[|task rest IH];intros trace result Run.
 - cbn[drain]in Run;inversion Run;subst;exists[];repeat split;reflexivity.
 - cbn[drain]in Run;destruct(wait_inv _ _ _ _ _ Run)as[reply[tail[Trace Next]]].
   destruct(IH _ _ Next)as[replies[Handles[Events Result]]].
   exists((task,reply)::replies);cbn[map fst snd];repeat split;congruence.
Qed.
End SourceParallelTaskReportFacts.
