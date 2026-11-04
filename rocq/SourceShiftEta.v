(** Lambda eta certification and the complete ordered stuck-irrelevance
    fallback commute with depth renaming, including verified body-type checks. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreCertificates SourceFrame SourceReduction SourceBinder
  SourceShift SourceShiftReduction SourceShiftCalls SourceShiftInferenceGuards SourceShiftStructure SourceShiftProofIrrelevance.
Unset Implicit Arguments.
Module SourceShiftEta.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Theorem certificate:forall mode p d A body b,p<=d ->Frame d(ELam A body) ->Frame d b ->
  CoreCertificates.etaCert mode r env(S d)(shift p A)(shift p body)(shift p b)=CoreCertificates.etaCert mode r env d A body b.
Proof.
  intros mode p d A body b hpd hl hb;apply SourceReduction.frame_lam in hl as[hA[hbody[hbound hleaves]]].
  unfold CoreCertificates.etaCert;rewrite SourceShiftReduction.neutral;destruct(CoreCertificates.ioNeutral b);[|reflexivity].
  eapply bind_same;[apply io_shift;[exact shifts|exact hpd|exact hb]|intros tb htb].
  pose proof(io_frames env r frames d b tb hb htb)as hftb.
  eapply bind_same;[apply normal_shift;[exact shifts|exact hpd|exact hftb]|intros w hw].
  pose proof(normal_frames env r frames d tb w hftb hw)as hfw.
  destruct w;cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - apply SourceReduction.frame_pi in hfw as[hA2[hcod[hboundcod hleavescod]]].
    rewrite(equal_shift env r shifts p d w1 A hpd hA2 hA);apply bind_equal;intros eq heq;destruct eq;[|reflexivity].
    assert(hopen:Frame(S d)(instantiate1 body(EFVar d A)0))by(apply frame_open;assumption).
    assert(hcodopen:Frame(S d)(instantiate1 w2(EFVar d A)0))by(apply frame_open;assumption).
    assert(hba:Frame(S d)(EApp b(EFVar d A)))by(apply SourceReduction.frame_app;split;
      [apply SourceBinder.frame_weaken;exact hb|apply SourceBinder.frame_new;exact hA]).
    assert(happ:EApp(shift p b)(EFVar(S d)(shift p A))=shift p(EApp b(EFVar d A))).
    { cbn[shift];assert(h:(p<=?d)=true)by(apply Nat.leb_le;exact hpd);rewrite h;reflexivity. }
    rewrite <-(SourceShiftInferenceGuards.opening p d body A hpd),happ.
    rewrite(equal_shift env r shifts p(S d)_ _ ltac:(lia)hopen hba);apply bind_equal;intros eb heb;destruct eb;[|reflexivity].
    destruct(verifiedChecks mode);[|reflexivity].
    eapply bind_same;[apply full_shift;[exact shifts|lia|exact hopen]|intros bt hbt].
    rewrite <-(SourceShiftInferenceGuards.opening p d w2 A hpd).
    apply equal_shift;[exact shifts|lia|exact(full_frames env r frames(S d)_ bt hopen hbt)|exact hcodopen].
Qed.
Theorem stuck_irrelevance:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreCertificates.stuckIrrel r env(S d)(shift p a)(shift p b)=CoreCertificates.stuckIrrel r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CoreCertificates.stuckIrrel.
  rewrite(SourceShiftStructure.eta env r shifts frames p d a b hpd ha hb);apply bind_equal;intros ea hea;destruct ea;[reflexivity|].
  rewrite(SourceShiftStructure.eta env r shifts frames p d b a hpd hb ha);apply bind_equal;intros eb heb;destruct eb;[reflexivity|].
  rewrite(SourceShiftStructure.unit env r shifts frames p d a b hpd ha hb);apply bind_equal;intros eu heu;destruct eu;[reflexivity|].
  apply SourceShiftProofIrrelevance.proof_irrelevance;assumption.
Qed.
End Simulation.
End SourceShiftEta.
Print Assumptions SourceShiftEta.certificate.
Print Assumptions SourceShiftEta.stuck_irrelevance.
