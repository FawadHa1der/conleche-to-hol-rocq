(** Every collision before a free-slot result was occupied and did not
    match.  The distance is an ordinary natural, with the word counter
    proved equal to its non-wrapping sum. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeTrace AguaLArenaMemoRelation.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeTrace AguaLArenaMemoRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbeMiss.
Lemma walk_advance n j e : walk n j (Datatypes.S e)=walk n (probeNext n j) e.
Proof. induction e; [reflexivity|cbn [walk]; f_equal; exact IHe]. Qed.
Definition FailedSlot sl mt ex q b r j := probeValue sl b r j<>W 0 /\ probeMatch sl mt ex q b r j=false.
Local Opaque W U add sub probeValue probeKey probeMatch.
Theorem trace_miss sl mt ex q b n r j d values :
  ProbeTrace sl mt ex q b n r j d values ->
  forall found steps,values=[W 0;W 0;found;steps] -> exists distance,
    found=walk n j distance /\ U steps=U d+Z.of_nat distance /\
    probeValue sl b r found=W 0 /\
    forall e,(e<distance)%nat -> FailedSlot sl mt ex q b r (walk n j e).
Proof.
  intro Trace; induction Trace; intros found steps Eq.
  - discriminate.
  - assert (J:j=found) by exact (f_equal (fun xs=>nth 2 xs (W 0)) Eq).
    assert (D:d=steps) by exact (f_equal (fun xs=>nth 3 xs (W 0)) Eq).
    subst found steps; exists 0%nat; split; [reflexivity|split; [lia|split; [assumption|intros; lia]]].
  - assert (Bad:W 1=W 0) by exact (f_equal (fun xs=>hd (W 0) xs) Eq).
    contradiction (zero_not_one (eq_sym Bad)).
  - destruct (IHTrace found steps Eq) as [distance [Found [Steps [Free Earlier]]]].
    exists (Datatypes.S distance); split; [rewrite walk_advance; exact Found|split].
    + rewrite (probe_counter_next n d H) in Steps; rewrite Nat2Z.inj_succ; lia.
    + split; [exact Free|intros e Before; destruct e as [|e]].
      * cbn [walk]; split; assumption.
      * rewrite walk_advance; apply Earlier; lia.
Qed.
Theorem probe_miss sl mt ex q b n r j d found steps :
  probe sl mt ex q b n r j d=[W 0;W 0;found;steps] -> exists distance,
    found=walk n j distance /\ U steps=U d+Z.of_nat distance /\
    probeValue sl b r found=W 0 /\
    forall e,(e<distance)%nat -> FailedSlot sl mt ex q b r (walk n j e).
Proof. exact (trace_miss sl mt ex q b n r j d _ (probe_trace sl mt ex q b n r j d) found steps). Qed.
Print Assumptions probe_miss.
End AguaLArenaProbeMiss.
