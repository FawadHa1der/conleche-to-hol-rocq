(** Exact short-circuit slotIs/slotTablesIs/slotOk/commitOk/goodB
    evaluation using actual slot-thunk reads. Failed base/counter/pin
    guards do not force a promise. Completed goodB agrees with the
    existing source checker in the final observed logical view. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality SourceDeferredBase SourceDeferredSlots SourceDiagnosticResult
 SourceDiagnosticWorkerResult SourcePins SourcePromiseSlotProgram SourceDeferredPromiseLookup
 SourceDeferredPromiseTrace SourcePromiseArrayHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCommitQueries.
Module Q:=SourcePromiseSlotProgram.
Module D:=SourceDeferredBase.
Module C:=SourceDeferredSlots.
Definition andThen(first second:Q.Program bool):=Q.bind bool bool first(fun value=>if value then second else Q.ret bool false).
Definition slotIs key index ci:=Q.read bool key(fun slot=>Q.ret bool(match slot with
 |Some(cs,_)=>match nth_error cs index with Some found=>ci_eqb found ci|None=>false end|None=>false end)).
Definition slotTablesIs key tables:=Q.read bool key(fun slot=>Q.ret bool(match slot with
 |Some(_,found)=>C.tablesEq found tables|None=>false end)).
Definition slotOk hash base tables count ci:=match D.baseGet hash base(ci_name ci)with
 |None=>Q.ret bool false|Some(c,(key,index))=>if c=?count then andThen(slotIs key index ci)(slotTablesIs key tables)else Q.ret bool false end.
Fixpoint slotsOk hash base tables count constants:Q.Program bool:=match constants with
 |[]=>Q.ret bool true|ci::rest=>andThen(slotOk hash base tables count ci)(slotsOk hash base tables(S count)rest)end.
Definition commitOk hash base count constants tables:=andThen(slotsOk hash base tables count constants)
 (Q.ret bool(forallb(fun t=>existsb(fun ci=>Name_eqb(ci_name ci)(pt_structName t))constants)tables)).
Definition goodB ds hash base vis key(result:SourceDiagnosticResult.Result SourceRecordInstall.SourceRecordInstall.Output):=match nth_error ds key,nth_error vis key with
 |Some d,Some count=>if SourcePins.andPinOk d then match result with
   |inl _=>Q.ret bool true|inr(constants,tables,_)=>commitOk hash base count constants tables end else Q.ret bool false
 |_,_=>Q.ret bool false end.
Theorem and_exact slots first second:Q.interpret bool(andThen first second)slots=Q.interpret bool first slots&&Q.interpret bool second slots.
Proof. unfold andThen;rewrite Q.bind_interpret;destruct(Q.interpret bool first slots);reflexivity. Qed.
Theorem slot_exact slots key index ci:Q.interpret bool(slotIs key index ci)slots=C.slotIs slots key index ci.
Proof. unfold slotIs,C.slotIs,D.slotGet;cbn[Q.interpret];destruct(nth_error slots key)as[[cs tables]|];reflexivity. Qed.
Theorem tables_exact slots key tables:Q.interpret bool(slotTablesIs key tables)slots=C.slotTablesIs slots key tables.
Proof. unfold slotTablesIs,C.slotTablesIs,D.slotTables;cbn[Q.interpret];destruct(nth_error slots key)as[[cs found]|];reflexivity. Qed.
Theorem one_exact hash base slots tables count ci:Q.interpret bool(slotOk hash base tables count ci)slots=C.slotOk hash base slots tables count ci.
Proof.
 unfold slotOk,C.slotOk;destruct(D.baseGet hash base(ci_name ci))as[[c[key index]]|];[|reflexivity].
 destruct(c=?count);[rewrite and_exact,slot_exact,tables_exact;reflexivity|reflexivity].
Qed.
Theorem list_exact hash base slots tables constants:forall count,Q.interpret bool(slotsOk hash base tables count constants)slots=C.slotsOk hash base slots tables count constants.
Proof. induction constants;intro count;[reflexivity|cbn[slotsOk C.slotsOk];rewrite and_exact,one_exact,IHconstants;reflexivity]. Qed.
Theorem commit_exact hash base slots count constants tables:Q.interpret bool(commitOk hash base count constants tables)slots=C.commitOk hash base slots count constants tables.
Proof. unfold commitOk,C.commitOk;rewrite and_exact,list_exact;reflexivity. Qed.
Theorem exact ds hash base slots vis key result:Q.interpret bool(goodB ds hash base vis key result)slots=SourceDiagnosticWorkerResult.goodB ds hash base slots vis key result.
Proof.
 unfold goodB,SourceDiagnosticWorkerResult.goodB;destruct(nth_error ds key)as[d|],(nth_error vis key)as[count|];try reflexivity.
 destruct(SourcePins.andPinOk d);[destruct result as[error|[[constants tables]group]];[reflexivity|apply commit_exact]|reflexivity].
Qed.
Theorem completed ds hash base vis key result states answer out:
 Q.Runs bool(goodB ds hash base vis key result)states answer out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticWorkerResult.goodB ds hash base(SourceDeferredPromiseTrace.snapshot out)vis key result=answer.
Proof. intros Run Good;rewrite<-exact;eapply Q.completed;[exact Run|exact Good]. Qed.
Theorem retained ds hash base vis key result states answer mid out:
 Q.Runs bool(goodB ds hash base vis key result)states answer mid->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticWorkerResult.goodB ds hash base(SourceDeferredPromiseTrace.snapshot out)vis key result=answer.
Proof. intros Run Good Later;rewrite<-exact;eapply Q.retained;[exact Run|exact Good|exact Later]. Qed.
End SourcePromiseCommitQueries.
Print Assumptions SourcePromiseCommitQueries.exact.
Print Assumptions SourcePromiseCommitQueries.completed.
Print Assumptions SourcePromiseCommitQueries.retained.
