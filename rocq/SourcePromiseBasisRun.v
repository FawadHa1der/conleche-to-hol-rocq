(** Completed basis/quotient deferred-query executions give the actual
    diagnostic checker result and exact unchanged cache state. Freshness
    and pinned Eq are evaluated by the program, not premises. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticBasis SourcePromiseBasisQueries
 SourcePromiseLocalIndex SourcePromiseQueryProgram SourceWorkerView SourceDeferredBase
 SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePromiseArrayHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseBasisRun.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseBasisQueries.
Definition view hash base below states:=SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot states)below.
Theorem observed hash base below program states events result out:
 Q.Runs hash base below B.Result program states events result out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.interpret B.Result program(SourceIndex.find(view hash base below out))(SourceIndex.rawTable(view hash base below out))=result.
Proof.
 intros Run Good;transitivity(Q.interpret B.Result program
 (SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply Q.completed;[exact Run|exact Good].
Qed.
Theorem basis hash base below kind states events result out cache:
 Q.Runs hash base below B.Result(B.check[]kind)states events result out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticBasis.check(view hash base below out)kind cache=B.finish(view hash base below out)cache result.
Proof.
 intros Run Good;change(SourceDiagnosticBasis.check(SourcePromiseLocalIndex.extend(view hash base below out)[])kind cache=B.finish(view hash base below out)cache result).
 rewrite(B.check_source(view hash base below out)[]kind cache(SourceWorkerView.below _ _ _ _)).
 change(B.finish(view hash base below out)cache(Q.interpret B.Result(B.check[]kind)
 (SourceIndex.find(view hash base below out))(SourceIndex.rawTable(view hash base below out)))=B.finish(view hash base below out)cache result).
 rewrite(observed hash base below _ states events result out Run Good);reflexivity.
Qed.
Theorem quotient hash base below kind cv states events result out cache:
 Q.Runs hash base below B.Result(B.quotient[]kind cv)states events result out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticBasis.quotient(view hash base below out)kind cv cache=B.finish(view hash base below out)cache result.
Proof.
 intros Run Good;change(SourceDiagnosticBasis.quotient(SourcePromiseLocalIndex.extend(view hash base below out)[])kind cv cache=B.finish(view hash base below out)cache result).
 rewrite(B.quotient_source(view hash base below out)[]kind cv cache(SourceWorkerView.below _ _ _ _)).
 change(B.finish(view hash base below out)cache(Q.interpret B.Result(B.quotient[]kind cv)
 (SourceIndex.find(view hash base below out))(SourceIndex.rawTable(view hash base below out)))=B.finish(view hash base below out)cache result).
 rewrite(observed hash base below _ states events result out Run Good);reflexivity.
Qed.
Theorem sound hash base below cv states events result out cache:
 Q.Runs hash base below B.Result(B.sound[]cv)states events result out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticBasis.sound(view hash base below out)cv cache=B.finish(view hash base below out)cache result.
Proof.
 intros Run Good;change(SourceDiagnosticBasis.sound(SourcePromiseLocalIndex.extend(view hash base below out)[])cv cache=B.finish(view hash base below out)cache result).
 rewrite(B.sound_source(view hash base below out)[]cv cache).
 change(B.finish(view hash base below out)cache(Q.interpret B.Result(B.sound[]cv)
 (SourceIndex.find(view hash base below out))(SourceIndex.rawTable(view hash base below out)))=B.finish(view hash base below out)cache result).
 rewrite(observed hash base below _ states events result out Run Good);reflexivity.
Qed.
End SourcePromiseBasisRun.
Print Assumptions SourcePromiseBasisRun.basis.
Print Assumptions SourcePromiseBasisRun.quotient.
Print Assumptions SourcePromiseBasisRun.sound.
