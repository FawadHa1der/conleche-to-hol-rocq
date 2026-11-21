(** Source coarse slot chunks and finer dependency-state chunks allocate
    every record once in source order. This checks the initialized value
    arrays; task joins and native allocation/marking are separate effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourcePredictionCoverage SourcePromiseSlots SourcePromiseProtocol
 SourceTypedRefProtocol SourceInstallRecordState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallChunkInitialization.
Module C:=SourcePredictionCoverage.
Lemma constant A(value:A)(xs:list nat):map(fun _=>value)xs=repeat value(length xs).
Proof. induction xs;[reflexivity|cbn[map repeat length];rewrite IHxs;reflexivity]. Qed.
Definition filled A(value:A)pairs:=concat(map(fun p=>repeat value(snd p-fst p))pairs).
Lemma values A(value:A)pairs:filled A value pairs=map(fun _=>value)(concat(map C.recordsOf pairs)).
Proof.
 induction pairs as[|[lo hi]pairs IH];[reflexivity|].
 cbn[filled map concat fst snd];rewrite map_app,<-IH;f_equal.
 unfold C.recordsOf;cbn[fst snd];rewrite constant,length_seq;reflexivity.
Qed.
Theorem assembled A(value:A)n parts:0<parts->filled A value(C.chunkBounds n parts)=repeat value n.
Proof. intro Parts;rewrite values,(C.chunks n parts Parts),constant,length_seq;reflexivity. Qed.
Definition promises A n parts:=concat(map(fun p=>SourcePromiseSlots.chunk A(fst p)(snd p))(C.chunkBounds n parts)).
Definition records A n parts:list(SourceTypedRefProtocol.State(SourceInstallRecordState.RecordState A)bool):=
 filled _ (SourceTypedRefProtocol.initial(SourceInstallRecordState.Free A))(C.chunkBounds n parts).
Theorem promises_initial A n parts:0<parts->promises A n parts=repeat(SourcePromiseProtocol.initial A)n.
Proof. intro Parts;apply assembled;exact Parts. Qed.
Theorem records_initial A n parts:0<parts->records A n parts=
 repeat(@SourceTypedRefProtocol.initial(SourceInstallRecordState.RecordState A)bool(SourceInstallRecordState.Free A))n.
Proof. intro Parts;apply assembled;exact Parts. Qed.
Definition parts jobs:=Nat.max 1 jobs.
Definition fineParts jobs:=8*parts jobs.
Theorem parts_positive jobs:0<parts jobs.
Proof. unfold parts;pose proof(Nat.le_max_l 1 jobs);lia. Qed.
Theorem fine_positive jobs:0<fineParts jobs.
Proof. unfold fineParts;pose proof(parts_positive jobs);lia. Qed.
Theorem source_promises A n jobs:promises A n(parts jobs)=repeat(SourcePromiseProtocol.initial A)n.
Proof. apply promises_initial,parts_positive. Qed.
Theorem source_records A n jobs:records A n(fineParts jobs)=
 repeat(@SourceTypedRefProtocol.initial(SourceInstallRecordState.RecordState A)bool(SourceInstallRecordState.Free A))n.
Proof. apply records_initial,fine_positive. Qed.
End SourceInstallChunkInitialization.
Print Assumptions SourceInstallChunkInitialization.source_promises.
Print Assumptions SourceInstallChunkInitialization.source_records.
