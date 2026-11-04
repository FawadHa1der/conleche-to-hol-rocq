(** Structure eta and unit certificates preserve their results under source
    depth renaming, with all query frames recovered from actual operands and
    recursive inference/normalization results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreCertificates SourceFrame SourceShift SourceShiftReduction
  SourceShiftCalls SourceShiftLists.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftStructure.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Theorem eta_with:forall p d a b w,p<=d ->Frame d a ->Frame d b ->Frame d w ->
  CoreCertificates.structEtaCertWith r env(S d)(shift p a)(shift p b)(shift p w)=CoreCertificates.structEtaCertWith r env d a b w.
Proof.
  intros p d a b w hpd ha hb hw;unfold CoreCertificates.structEtaCertWith.
  rewrite !SourceShift.head,!SourceShift.args,!length_map;destruct(getAppFn a);cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
    destruct(length(getAppArgs a)=?numParams+numFields);[|reflexivity].
    destruct(getAppFn w);cbn[shift];try reflexivity.
    + destruct(p<=?n0);reflexivity.
    + destruct(Env_find env n0)as[ci|];[destruct ci|];try reflexivity.
      destruct(caps_eta caps&&Name_eqb(caps_etaCtor caps)n&&negb(Name_mem n0 reservedBasisNames)&&negb(Name_mem n reservedBasisNames)&&
        (length(getAppArgs w)=?caps_etaParams caps)&&(length l0=?length(cv_lparams val0))&&
        CoreCertificates.namesEq(cv_lparams val)(cv_lparams val0)&&MajorPreparation.MajorPreparation.towerSlotsAll env n0(caps_etaFields caps));[|reflexivity].
      apply bind_equal;intros ul hul;destruct ul;[|reflexivity];unfold CoreCertificates.defEqList.
      rewrite firstn_map,(SourceShiftLists.comparison env r shifts
        (firstn(caps_etaParams caps)(getAppArgs a))(getAppArgs w)p d hpd
        (SourceShiftLists.first_frames d(getAppArgs a)(caps_etaParams caps)(SourceShiftLists.args_frame d a ha))
        (SourceShiftLists.args_frame d w hw)).
      apply bind_equal;intros ps hps;destruct ps;[|reflexivity].
      rewrite skipn_map,SourceShiftLists.projections.
      apply SourceShiftLists.comparison;[exact shifts|exact hpd| |].
      * apply SourceShiftLists.skip_frames,SourceShiftLists.args_frame;exact ha.
      * apply SourceShiftLists.projection_frames;exact hb.
Qed.
Theorem eta:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreCertificates.structEtaCert r env(S d)(shift p a)(shift p b)=CoreCertificates.structEtaCert r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CoreCertificates.structEtaCert;rewrite SourceShiftReduction.eta_shape.
  destruct(CoreCertificates.etaCtorShape env a);[|reflexivity].
  eapply bind_same;[apply io_shift;[exact shifts|exact hpd|exact hb]|intros tb htb].
  pose proof(io_frames env r frames d b tb hb htb)as hftb.
  eapply bind_same;[apply normal_shift;[exact shifts|exact hpd|exact hftb]|intros w hw].
  apply eta_with;[exact hpd|exact ha|exact hb|exact(normal_frames env r frames d tb w hftb hw)].
Qed.
Theorem unit:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreCertificates.structUnitCert r env(S d)(shift p a)(shift p b)=CoreCertificates.structUnitCert r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CoreCertificates.structUnitCert.
  eapply bind_same;[apply io_shift;[exact shifts|exact hpd|exact ha]|intros ta hta].
  pose proof(io_frames env r frames d a ta ha hta)as hfta.
  eapply bind_same;[apply normal_shift;[exact shifts|exact hpd|exact hfta]|intros wta hwta].
  pose proof(normal_frames env r frames d ta wta hfta hwta)as hfwta.
  rewrite SourceShift.head,SourceShift.args,length_map;destruct(getAppFn wta);cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
    destruct(caps_unitlike caps&&negb(Name_mem n reservedBasisNames)&&(length(getAppArgs wta)=?caps_unitParams caps)&&(length l=?length(cv_lparams val)));[|reflexivity].
    eapply bind_same;[apply io_shift;[exact shifts|exact hpd|exact hb]|intros tb htb].
    pose proof(io_frames env r frames d b tb hb htb)as hftb.
    eapply bind_same;[apply normal_shift;[exact shifts|exact hpd|exact hftb]|intros wtb hwtb].
    pose proof(normal_frames env r frames d tb wtb hftb hwtb)as hfwtb.
    pose proof(equal_shift env r shifts p d wta wtb hpd hfwta hfwtb)as hc.
    destruct wtb;try exact hc;try reflexivity.
    cbn[shift]in *;destruct(p<=?n0);exact hc.
Qed.
End Simulation.
End SourceShiftStructure.
Print Assumptions SourceShiftStructure.eta.
Print Assumptions SourceShiftStructure.unit.
