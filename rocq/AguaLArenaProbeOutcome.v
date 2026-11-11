(** Observable results of a complete cons-table probe.  Hits carry the
    actual slot/key/record-match facts, and misses carry an actual free slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeTrace.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbeOutcome.
Definition ProbeOutcome sl mt ex q b n r values := values=[] \/
  exists j d,U d<U n /\
    ((values=[W 0;W 0;j;d] /\ probeValue sl b r j=W 0) \/
     (values=[W 1;sub (probeValue sl b r j) (W 1);j;d] /\
       probeValue sl b r j<>W 0 /\ probeKey sl r j=q /\
       (ex=true \/ mt (sub (probeValue sl b r j) (W 1))=true))).
Theorem trace_outcome sl mt ex q b n r j d values :
  ProbeTrace sl mt ex q b n r j d values -> ProbeOutcome sl mt ex q b n r values.
Proof.
  intro Trace; induction Trace.
  - left; reflexivity.
  - right; exists j,d; split; [assumption|left; auto].
  - right; exists j,d; split; [assumption|right; split; [reflexivity|split; [assumption|]]].
    unfold probeMatch in H1; apply andb_true_iff in H1; destruct H1 as [Key Match].
    split; [apply eqb_spec; exact Key|apply orb_true_iff; exact Match].
  - exact IHTrace.
Qed.
Theorem probe_outcome sl mt ex q b n r j d :
  ProbeOutcome sl mt ex q b n r (probe sl mt ex q b n r j d).
Proof. apply trace_outcome with (j:=j) (d:=d),probe_trace. Qed.
Theorem trace_slot_bounded sl mt ex q b n r j d values :
  ProbeTrace sl mt ex q b n r j d values -> U j<U n ->
  values=[] \/ exists found i j' d',values=[found;i;j';d'] /\ U j'<U n /\ U d'<U n.
Proof.
  intro Trace; induction Trace; intro Index.
  - left; reflexivity.
  - right; exists (W 0),(W 0),j,d; auto.
  - right; exists (W 1),(sub (probeValue sl b r j) (W 1)),j,d; auto.
  - apply IHTrace,probe_next_bounded; exact Index.
Qed.
Theorem probe_slot_bounded sl mt ex q b n r j d : U j<U n ->
  probe sl mt ex q b n r j d=[] \/ exists found i j' d',
    probe sl mt ex q b n r j d=[found;i;j';d'] /\ U j'<U n /\ U d'<U n.
Proof. exact (trace_slot_bounded sl mt ex q b n r j d _ (probe_trace sl mt ex q b n r j d)). Qed.
Print Assumptions probe_outcome.
End AguaLArenaProbeOutcome.
