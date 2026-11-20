(** Phase-boundary output is still fallible IO.  A normal return retains
    the previously computed verdict; a write failure or RSS panic need
    not return any verdict at all. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import SourceStats SourceStatsIO SourceSerialHeartbeat
 SourceIOEffects SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourcePhaseIO.
Definition heartbeat stride line:Program unit:=if 0<?stride then
 SourceSerialHeartbeat.writeFlush(SourceStats.text("con-leche: "%string)++line++[10])else Return tt.
Fixpoint heartbeats stride lines:Program unit:=match lines with
 |[]=>Return tt|line::rest=>bind(heartbeat stride line)(fun _=>heartbeats stride rest)end.
Definition finish{A}stride lines(stats:Program unit)(result:A):Program A:=
 bind(heartbeats stride lines)(fun _=>bind stats(fun _=>Return result)).
Theorem finish_normal A stride lines stats(result:A)events value:
 Runs(finish stride lines stats result)events(Normal value)->value=result.
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[u[a[b[E[First Next]]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Next)as[v[c[d[E2[Stats Done]]]]].
 inversion Done;reflexivity.
Qed.
Theorem heartbeat_no_exit stride line:NoExit(heartbeat stride line).
Proof. unfold heartbeat;destruct(0<?stride);[apply SourceSerialHeartbeat.write_no_exit|constructor]. Qed.
Theorem heartbeats_no_exit stride lines:NoExit(heartbeats stride lines).
Proof. induction lines;cbn[heartbeats];[constructor|apply no_exit_bind;[apply heartbeat_no_exit|intro;exact IHlines]]. Qed.
Theorem finish_no_exit A stride lines stats(result:A):NoExit stats->NoExit(finish stride lines stats result).
Proof. intro Good;apply no_exit_bind;[apply heartbeats_no_exit|intro;apply no_exit_bind;[exact Good|intro;constructor]]. Qed.
End SourcePhaseIO.
Print Assumptions SourcePhaseIO.finish_normal.
