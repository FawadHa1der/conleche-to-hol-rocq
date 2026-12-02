(** The last diagnostic in Driver/ParInstall.lean, after stopWorkers.
    Times are natural numbers, so subtraction is saturating. Counter
    nanoseconds are divided by one million before decimal rendering.
    A missing counter follows the panic branch; it is never silently zero.
    The enclosing control supplies the actual reference read and stride. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceStats SourceSerialHeartbeat SourceIOEffects
 SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceParallelPostCommitIO.
Record Times:=times{t0:nat;tA:nat;tA0:nat;tAprime:nat;tB:nat;tC0:nat;tC:nat;tD:nat}.
Definition line times gate tE tF sleeps waited installed busy:=
 SourceStats.text("con-leche: parallel install: records marked persistent "%string)++
 SourceStats.digits(tA0 times-tA times)++SourceStats.text(" ms, prediction+base "%string)++
 SourceStats.digits(tAprime times-tA0 times)++SourceStats.text(" ms, gate "%string)++
 SourceStats.digits gate++SourceStats.text(", slots "%string)++
 SourceStats.digits(tC0 times-tB times)++SourceStats.text(" ms, dependencies "%string)++
 SourceStats.digits(tC times-tC0 times)++SourceStats.text(" ms, dependents "%string)++
 SourceStats.digits(tD times-tC times)++SourceStats.text(" ms, commit "%string)++
 SourceStats.digits(tE-tD times)++SourceStats.text(" ms, stop "%string)++
 SourceStats.digits(tF-tE)++SourceStats.text(" ms (t="%string)++
 SourceStats.digits(tF-t0 times)++SourceStats.text(" ms); commit thread: "%string)++
 SourceStats.digits sleeps++SourceStats.text(" sleeps on a worker ("%string)++
 SourceStats.digits(waited/1000000)++SourceStats.text(" ms), "%string)++
 SourceStats.digits installed++SourceStats.text(" records installed itself ("%string)++
 SourceStats.digits(busy/1000000)++SourceStats.text(" ms)"%string)++[10].
Definition emit times gate tE tF counters:Program unit:=match counters with
 |sleeps::waited::installed::busy::_=>
   SourceSerialHeartbeat.writeFlush(line times gate tE tF sleeps waited installed busy)
 |_=>Panic(SourceStats.text("index out of bounds"%string))end.
Definition finish{A}times gate tE tF counters(result:A):Program A:=
 bind(emit times gate tE tF counters)(fun _=>Return result).
Theorem normal A times gate tE tF counters(result value:A)events:
 Runs(finish times gate tE tF counters result)events(Normal value)->value=result.
Proof.
 intro Actual;destruct(bind_normal_inv _ _ _ _ _ _ Actual)as[u[first[last[Events[Output Returned]]]]].
 inversion Returned;reflexivity.
Qed.
Theorem emit_no_exit times gate tE tF counters:NoExit(emit times gate tE tF counters).
Proof.
 destruct counters as[|a[|b[|c[|d rest]]]];cbn[emit];
 [constructor|constructor|constructor|constructor|apply SourceSerialHeartbeat.write_no_exit].
Qed.
Theorem finish_no_exit A times gate tE tF counters(result:A):
 NoExit(finish times gate tE tF counters result).
Proof. apply no_exit_bind;[apply emit_no_exit|intro;constructor]. Qed.
Theorem short_counters times gate tE tF counters events out:
 List.length counters<4->~Runs(emit times gate tE tF counters)events out.
Proof.
 intros Short Actual.
 destruct counters as[|a[|b[|c[|d rest]]]];cbn[List.length]in Short;try lia;
 cbn[emit]in Actual;inversion Actual.
Qed.
End SourceParallelPostCommitIO.
