(** Literal normalization and the complete projection selector under source
    depth renaming, with in-range field selection derived from actual guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreLiterals CoreReduction
  SourceFrame SourceShift SourceShiftCalls SourceShiftReduction SourceShiftLists CachedLiteralReduction CachedIotaReduction CachedStructureCertificates.
Unset Implicit Arguments.
Module SourceShiftProjection.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls.
Definition select mode env sn i c:option Expr:=match Env_findProj env sn i with
  |Some entry=>match getAppFn c with
    |EConst k us=>let xs:=getAppArgs c in
      if Name_eqb k(pe_ctor entry)&&(i<?pe_numFields entry)&&
        (length xs=?pe_numParams entry+pe_numFields entry)&&
        (length us=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry us then
        if CoreReduction.projCertAt env(verifiedChecks mode)k xs then
          Some(nth(pe_numParams entry+i)xs(EBVar 0))else None
      else None|_=>None end|None=>None end.
Lemma certificate:forall env verified c xs p,
  CoreReduction.projCertAt env verified c(map(shift p)xs)=CoreReduction.projCertAt env verified c xs.
Proof.
  intros;unfold CoreReduction.projCertAt;destruct verified;[unfold CoreReduction.projCert;rewrite length_map|];reflexivity.
Qed.
Lemma selected_shift:forall mode env sn i c p,select mode env sn i(shift p c)=option_map(shift p)(select mode env sn i c).
Proof.
  intros;unfold select;destruct(Env_findProj env sn i)as[entry|];[|reflexivity];rewrite SourceShift.head.
  destruct(getAppFn c);cbn[shift option_map];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - rewrite SourceShift.args,length_map,certificate.
    destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
      (length(getAppArgs c)=?pe_numParams entry+pe_numFields entry)&&
      (length l=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry l);[|reflexivity].
    destruct(CoreReduction.projCertAt env(verifiedChecks mode)n(getAppArgs c));[|reflexivity];cbn[option_map].
    rewrite <-(map_nth(shift p)(getAppArgs c)(EBVar 0)(pe_numParams entry+i));reflexivity.
Qed.
Lemma selected_frame:forall mode env d sn i c v,Frame d c ->select mode env sn i c=Some v ->Frame d v.
Proof.
  intros mode env d sn i c v hc hr;unfold select in hr;destruct(Env_findProj env sn i)as[entry|];[|discriminate].
  destruct(getAppFn c);try discriminate.
  destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
    (length(getAppArgs c)=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry l)eqn:hguard;[|discriminate].
  destruct(CoreReduction.projCertAt env(verifiedChecks mode)n(getAppArgs c));[|discriminate].
  inversion hr;subst;apply CachedIotaReduction.nth_frame;[apply SourceShiftLists.args_frame;exact hc|].
  repeat rewrite andb_true_iff in hguard;destruct hguard as[[[[hn hi]hlen]hu]hfire];apply Nat.ltb_lt in hi;apply Nat.eqb_eq in hlen;lia.
Qed.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Lemma literal:forall p d e,p<=d ->Frame d e ->
  projLitToCtor(CoreReduction.checkerOps r)env(S d)(shift p e)=mapResult(shift p)(projLitToCtor(CoreReduction.checkerOps r)env d e).
Proof.
  intros p d e hpd he;destruct e;cbn[shift CoreLiterals.projLitToCtor mapResult ret];try reflexivity.
  - destruct(p<=?n);cbn[CoreLiterals.projLitToCtor];reflexivity.
  - destruct l;[reflexivity|];destruct(strLitSupported env);[|reflexivity].
    cbn[CoreReduction.checkerOps opWhnf];pose proof(normal_shift env r shifts p d(strLitToConstructor l)hpd(CachedLiteralReduction.str_frame d l))as h.
    rewrite SourceShiftReduction.string_constructor in h;exact h.
Qed.
Lemma literal_frame:forall d e v,Frame d e ->projLitToCtor(CoreReduction.checkerOps r)env d e=ret v ->Frame d v.
Proof.
  intros d e v he hr;destruct e;cbn[CoreLiterals.projLitToCtor]in hr;try solve[inversion hr;subst;exact he].
  destruct l;[inversion hr;subst;exact he|];destruct(strLitSupported env);[|inversion hr;subst;exact he].
  eapply normal_frames;[exact frames|apply CachedLiteralReduction.str_frame|exact hr].
Qed.
Lemma reference:forall mode d sn i c,CoreReduction.reduceProjCore mode r env d sn i c=
  bind(projLitToCtor(CoreReduction.checkerOps r)env d c)(fun w=>ret(select mode env sn i w)).
Proof.
  intros;unfold CoreReduction.reduceProjCore;apply CachedStructureCertificates.bind_congr;intro w;unfold select.
  destruct(Env_findProj env sn i)as[entry|];[|reflexivity];destruct(getAppFn w);try reflexivity.
  destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
    (length(getAppArgs w)=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry l);[|reflexivity].
  destruct(CoreReduction.projCertAt env(verifiedChecks mode)n(getAppArgs w));reflexivity.
Qed.
Theorem projection:forall mode p d sn i c,p<=d ->Frame d c ->
  CoreReduction.reduceProjCore mode r env(S d)sn i(shift p c)=mapResult(option_map(shift p))(CoreReduction.reduceProjCore mode r env d sn i c).
Proof.
  intros;rewrite !reference;eapply bind_map;[apply literal;assumption|intros w hw].
  rewrite selected_shift;reflexivity.
Qed.
Theorem projection_frame:forall mode d sn i c v,Frame d c ->CoreReduction.reduceProjCore mode r env d sn i c=ret(Some v) ->Frame d v.
Proof.
  intros mode d sn i c v hc hr;rewrite reference in hr;apply bind_ok in hr as[w[hw hr]].
  injection hr as hr;eapply selected_frame;[eapply literal_frame;[exact hc|exact hw]|exact hr].
Qed.
End Simulation.
End SourceShiftProjection.
Print Assumptions SourceShiftProjection.projection.
Print Assumptions SourceShiftProjection.projection_frame.
