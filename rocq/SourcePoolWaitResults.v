(** Source checkPool's ordered IO.wait accumulator. Successful worker rows
    are prepended, statistics appended, and every worker failure replaces
    the remembered error. Thus the last failure in spawn order is reported.
    Actual task execution is a separate producer of these completed replies. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticFailure SourceStats SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolWaitResults.
Definition Rows:=SourceDiagnosticPoolTasks.Rows.
Definition Reply:=(SourceIOEffects.Text+(Rows*SourceStats.WStats))%type.
Record Acc:=mkAcc{groups:list Rows;stats:list SourceStats.WStats;failure:option SourceIOEffects.Text}.
Definition initial:=mkAcc[][]None.
Definition add(acc:Acc)(reply:Reply):=match reply with
 |inl error=>mkAcc(groups acc)(stats acc)(Some error)
 |inr(rows,worker)=>mkAcc(rows::groups acc)(stats acc++[worker])(failure acc)end.
Fixpoint gather(replies:list Reply)(acc:Acc):=match replies with
 |[]=>acc|reply::rest=>gather rest(add acc reply)end.
Fixpoint successful(replies:list Reply):list(Rows*SourceStats.WStats):=match replies with
 |[]=>[]|inl _::rest=>successful rest|inr result::rest=>result::successful rest end.
Fixpoint lastError(replies:list Reply):option SourceIOEffects.Text:=match replies with
 |[]=>None|reply::rest=>match lastError rest with
   |Some error=>Some error|None=>match reply with inl error=>Some error|inr _=>None end end end.
Theorem rows replies:forall acc,groups(gather replies acc)=rev(map fst(successful replies))++groups acc.
Proof.
 induction replies as[|[error|[rows worker]]rest IH];intro acc;cbn[gather successful map rev];
 [reflexivity|rewrite IH;reflexivity|].
 rewrite IH;cbn[map rev add groups];rewrite <-app_assoc;reflexivity.
Qed.
Theorem reports replies:forall acc,stats(gather replies acc)=stats acc++map snd(successful replies).
Proof.
 induction replies as[|[error|[rows worker]]rest IH];intro acc;cbn[gather successful map];
 [symmetry;apply app_nil_r|rewrite IH;reflexivity|].
 rewrite IH;cbn[map add stats];rewrite <-app_assoc;reflexivity.
Qed.
Theorem failure_exact replies:forall acc,failure(gather replies acc)=
 match lastError replies with Some error=>Some error|None=>failure acc end.
Proof.
 induction replies as[|[error|[rows worker]]rest IH];intro acc;cbn[gather lastError];[reflexivity| |];
 rewrite IH;destruct(lastError rest);reflexivity.
Qed.
Theorem errors_none replies:lastError replies=None<->Forall(fun reply=>exists result,reply=inr result)replies.
Proof.
 induction replies as[|[error|result]rest IH];cbn[lastError].
 - split;[intro;constructor|intro;reflexivity].
 - destruct(lastError rest);split;intro H;try discriminate;inversion H as[|a l Head Tail];destruct Head as[x Equal];discriminate.
 - destruct(lastError rest)eqn:Last.
   + split;[discriminate|intro All;inversion All;apply <-IH in H2;discriminate].
   + split;[intro;constructor;[eexists;reflexivity|apply IH;reflexivity]|intro;reflexivity].
Qed.
Theorem normal payloads:gather(map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads)initial=
 mkAcc(rev(map fst payloads))(map snd payloads)None.
Proof.
 assert(Success:successful(map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads)=payloads).
 {induction payloads;cbn;f_equal;assumption. }
 assert(NoError:lastError(map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads)=None).
 {clear Success;induction payloads;[reflexivity|cbn[lastError map];rewrite IHpayloads;reflexivity]. }
 pose proof(rows (map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads) initial)as RowsOut;pose proof(reports (map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads) initial)as StatsOut;pose proof(failure_exact (map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads) initial)as FailureOut.
 rewrite Success in RowsOut,StatsOut;rewrite NoError in FailureOut.
 cbn[initial groups stats failure]in RowsOut,StatsOut,FailureOut;rewrite app_nil_r in RowsOut.
 destruct(gather(map(@inr SourceIOEffects.Text (Rows*SourceStats.WStats))payloads)initial);
 cbn[groups stats failure]in RowsOut,StatsOut,FailureOut;subst;reflexivity.
Qed.
End SourcePoolWaitResults.
Print Assumptions SourcePoolWaitResults.failure_exact.
Print Assumptions SourcePoolWaitResults.normal.
