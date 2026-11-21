(** Macro-boundary invariant for constructing monitored schedules. Every
    worker gate is Ready and the counter mutex is available. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolGateInvariant
 SourcePoolProgressCounter SourcePoolProgressInvariant SourcePoolWaitResults ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredReady.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolProgressCounter.
Module W:=SourcePoolWaitResults.
Definition Good s:=Forall(fun g=>g=M.Ready)(M.gates s) /\
 length(M.gates s)=length(T.locals(M.timed s)) /\ C.Good(M.counter s) /\
 C.phase(M.counter s)=C.Unlocked /\ W.failure(M.waited s)=None.
Theorem initial stride count n:Good(M.initial stride count n).
Proof.
 split;[apply Forall_forall;intros g In;apply repeat_spec in In;exact In|].
 split;[cbn[M.initial M.gates M.timed T.initial T.locals];rewrite !repeat_length;reflexivity|].
 split;[exact SourcePoolProgressInvariant.initial|split;reflexivity].
Qed.
Theorem gate s w local:Good s->nth_error(T.locals(M.timed s))w=Some local->nth_error(M.gates s)w=Some M.Ready.
Proof.
 intros[All[Size _]]Local;destruct(nth_error(M.gates s)w)as[g|]eqn:Gate.
 - apply nth_error_In in Gate;apply Forall_forall with(x:=g)in All;[subst g;reflexivity|exact Gate].
 - apply nth_error_None in Gate;rewrite Size in Gate;apply nth_error_None in Gate;congruence.
Qed.
Theorem linked s:Good s->SourcePoolGateInvariant.Good s.
Proof.
 intros[All _]w g Get;apply nth_error_In in Get;apply Forall_forall with(x:=g)in All;[subst g;exact I|exact Get].
Qed.
Theorem local_size core fe pcs action s out:T.step core fe pcs action s=Some out->length(T.locals out)=length(T.locals s).
Proof.
 unfold T.step;destruct(T.phase s);destruct action;intro Run;try discriminate.
 all:cbv beta iota zeta delta[T.advance T.beforeClock T.afterClock option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[T.locals T.withTasks T.withLocal];try reflexivity;apply ExportRoundsSet.size.
Qed.
Theorem frame s out:Good s->M.gates out=M.gates s->
 length(T.locals(M.timed out))=length(T.locals(M.timed s))->
 C.Good(M.counter out)->C.phase(M.counter out)=C.Unlocked->W.failure(M.waited out)=None->Good out.
Proof. intros[All[Size _]]Gates Locals Counter Unlocked Healthy;unfold Good;rewrite Gates,Locals;auto. Qed.
End SourcePoolMonitoredReady.
Print Assumptions SourcePoolMonitoredReady.local_size.
