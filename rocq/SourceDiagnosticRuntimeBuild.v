(** A finite record-order execution constructs every result reference and
    promise from their source initial states. Each step executes the
    claim/publication/store protocol; no ready packet is supplied. This
    establishes the value path, independently of scheduler refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceTypedRefProtocol SourceInstallRecordState SourceInstallRecordCalls
 SourceDiagnosticInstallPacket SourceDiagnosticInstallPublication SourceDiagnosticPromiseView
 SourceDiagnosticPromiseConstruction SourcePromiseProtocol SourceWorkerSlotPrefix SourceDiagnosticConstructedInstall
 ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticRuntimeBuild.
Module I:=SourceDiagnosticInstallPublication.
Module V:=SourceDiagnosticPromiseView.
Module C:=SourceDiagnosticPromiseConstruction.
Module P:=SourceDiagnosticInstallPacket.
Module R:=SourceInstallRecordCalls.
Module S:=SourceInstallRecordState.
Module T:=SourceTypedRefProtocol.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition expected:=I.expected mode fuel pins ds hash parts.
Definition initialRefs:list I.Ref:=repeat(T.initial(S.Free P.Packet))(length ds).
Definition install states refs k:=match nth_error refs k with
 |None=>None|Some ref=>match I.install mode fuel pins ds hash parts states ref k k with
   |None=>None|Some(next,stored,q)=>Some(next,ExportRoundsSet.set I.Ref refs k stored)end end.
Fixpoint build k:=match k with
 |0=>Some(C.initial ds,initialRefs)
 |S k=>match build k with None=>None|Some(states,refs)=>install states refs k end end.
Definition RefReady k(refs:list I.Ref):=length refs=length ds /\ forall j,j<length ds->exists ref,
 nth_error refs j=Some ref /\ R.Ready P.Packet
  (if j<?k then S.Done P.Packet(expected j)else S.Free P.Packet)ref.
Definition Ready k states refs:=C.Ready mode fuel pins ds hash parts k states /\ RefReady k refs.
Lemma initial_ready:Ready 0(C.initial ds)initialRefs.
Proof.
 split;[apply C.initial_ready|split;[unfold initialRefs;apply repeat_length|]].
 intros j Inside;exists(T.initial(S.Free P.Packet));split.
 - unfold initialRefs;apply C.repeat_at;exact Inside.
 - assert(Zero:(j<?0)=false)by(apply Nat.ltb_ge;lia);rewrite Zero;apply R.initial_ready.
Qed.
Theorem complete:0<parts->forall k,k<=length ds->exists states refs,
 build k=Some(states,refs) /\ Ready k states refs.
Proof.
 intro Parts;induction k as[|k IH];intro Bound.
 - exists(C.initial ds),initialRefs;split;[reflexivity|exact initial_ready].
 - destruct(IH ltac:(lia))as[states[refs[Built[[Size[Before[Settled Future]]][RefSize Refs]]]]].
   assert(Inside:k<length ds)by lia.
   destruct(Refs k Inside)as[ref[RefAt RefFree]];rewrite Nat.ltb_irrefl in RefFree.
   destruct(I.complete mode fuel pins ds hash parts states ref k k Parts Inside
     (Future k(Nat.le_refl k)Inside)Before RefFree)
    as[next[stored[Installed[Stored[After[NextSize[Observed Others]]]]]]].
   exists next,(ExportRoundsSet.set I.Ref refs k stored);split.
   + cbn[build];rewrite Built;change(install states refs k=Some(next,ExportRoundsSet.set I.Ref refs k stored)).
     unfold install;change(@nth_error I.Ref refs k=Some ref)in RefAt.
     rewrite RefAt. rewrite Installed. reflexivity.
   + split.
     * split;[rewrite NextSize;exact Size|split;[exact After|split]].
       -- intros j Earlier;destruct(Nat.eq_dec j k)as[->|Different].
          ++ destruct Observed as[out[At Read]];exists out,(SourceDiagnosticWorkerResult.SourceDiagnosticWorkerResult.slotOfRes(P.result(expected k)));split;assumption.
          ++ destruct(Settled j ltac:(lia))as[out[value[At Read]]];exists out,value;split;[rewrite Others by exact Different;exact At|exact Read].
       -- intros j Later InRange;rewrite Others by lia;apply Future;lia.
     * split;[rewrite ExportRoundsSet.size;exact RefSize|].
       intros j InRange;destruct(Nat.eq_dec j k)as[->|Different].
       -- exists stored;split.
          ++ rewrite ExportRoundsSet.lookup,Nat.eqb_refl;assert(InRefs:(k<?length refs)=true)by(apply Nat.ltb_lt;lia);rewrite InRefs;reflexivity.
          ++ assert(Earlier:(k<?S k)=true)by(apply Nat.ltb_lt;lia);rewrite Earlier;exact Stored.
       -- destruct(Refs j InRange)as[old[At ReadyOld]];exists old;split.
          ++ rewrite ExportRoundsSet.lookup;assert(Neq:(j=?k)=false)by(apply Nat.eqb_neq;lia);rewrite Neq;exact At.
          ++ assert(Same:(j<?S k)=(j<?k)).
             {destruct(j<?S k)eqn:L, (j<?k)eqn:R0;try reflexivity;
              apply Nat.ltb_lt in L || apply Nat.ltb_ge in L;
              apply Nat.ltb_lt in R0 || apply Nat.ltb_ge in R0;lia. }
             rewrite Same;exact ReadyOld.
Qed.
Theorem all_records:0<parts->exists states refs,build(length ds)=Some(states,refs) /\
 V.snapshot states=SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts /\
 length refs=length ds /\ (forall j,j<length ds->exists ref,nth_error refs j=Some ref /\
 R.Ready P.Packet(S.Done P.Packet(expected j))ref).
Proof.
 intro Parts;destruct(complete Parts(length ds)(Nat.le_refl _))as[states[refs[Built[[Size[Before Rest]][RefSize Refs]]]]].
 exists states,refs;split;[exact Built|split].
 - apply nth_error_ext;intro j;destruct(Nat.lt_ge_cases j(length ds))as[Inside|Outside].
   + apply Before;exact Inside.
   + assert(Left:nth_error(V.snapshot states)j=None).
     {apply nth_error_None;unfold V.snapshot;rewrite length_map,Size;lia. }
     assert(Right:nth_error(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)j=None).
     {apply nth_error_None;unfold SourceDiagnosticConstructedInstall.slots,SourceConstructedSlots.SourceConstructedSlots.all;
      rewrite SourceConstructedSlots.SourceConstructedSlots.size;lia. }
     rewrite Left,Right;reflexivity.
 - split;[exact RefSize|].
   intros j Inside;destruct(Refs j Inside)as[ref[At ReadyRef]];exists ref;split;[exact At|].
   assert(Earlier:(j<?length ds)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Earlier in ReadyRef;exact ReadyRef.
Qed.
End Program.
End SourceDiagnosticRuntimeBuild.
Print Assumptions SourceDiagnosticRuntimeBuild.complete.
Print Assumptions SourceDiagnosticRuntimeBuild.all_records.
