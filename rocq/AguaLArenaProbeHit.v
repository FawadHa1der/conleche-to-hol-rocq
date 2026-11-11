(** A hit of the actual cons probe identifies a matching, occupied slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeTrace AguaLArenaMemoRelation.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeTrace AguaLArenaMemoRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbeHit.
Local Opaque W U sub add probeValue probeKey.
Theorem trace_hit sl mt ex q b n r j d values :
  ProbeTrace sl mt ex q b n r j d values -> U j<U n ->
  forall i found steps,values=[W 1;i;found;steps] ->
    U found<U n /\ U steps<U n /\ probeValue sl b r found<>W 0 /\
    sub (probeValue sl b r found) (W 1)=i /\ probeKey sl r found=q /\
    (ex=true \/ mt i=true).
Proof.
  intro Trace; induction Trace; intros Index i found steps Eq.
  - discriminate.
  - assert (Bad:W 0=W 1) by exact (f_equal (fun xs=>hd (W 0) xs) Eq).
    contradiction (zero_not_one Bad).
  - assert (I:sub (probeValue sl b r j) (W 1)=i) by exact (f_equal (fun xs=>nth 1 xs (W 0)) Eq).
    assert (J:j=found) by exact (f_equal (fun xs=>nth 2 xs (W 0)) Eq).
    assert (D:d=steps) by exact (f_equal (fun xs=>nth 3 xs (W 0)) Eq).
    subst found steps i; split; [exact Index|split; [assumption|split; [assumption|split; [reflexivity|]]]].
    unfold probeMatch in H1; apply andb_true_iff in H1; destruct H1 as [Key Match].
    split; [apply eqb_spec; exact Key|apply orb_true_iff; exact Match].
  - apply IHTrace; [apply probe_next_bounded; exact Index|exact Eq].
Qed.
Theorem probe_hit sl mt ex q b n r j d i found steps : U j<U n ->
  probe sl mt ex q b n r j d=[W 1;i;found;steps] ->
  U found<U n /\ U steps<U n /\ probeValue sl b r found<>W 0 /\
  sub (probeValue sl b r found) (W 1)=i /\ probeKey sl r found=q /\ (ex=true \/ mt i=true).
Proof. intro Index; exact (trace_hit sl mt ex q b n r j d _ (probe_trace sl mt ex q b n r j d) Index i found steps). Qed.
Print Assumptions probe_hit.
End AguaLArenaProbeHit.
