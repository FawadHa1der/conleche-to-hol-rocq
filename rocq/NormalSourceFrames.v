(** The positivity walk preserves the source frame and hereditary
    annotation leaves when rebuilding its retained telescope. The only
    external structural service is the actual whnf result's frame/leaf
    preservation, already part of SourceClaims.Red. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts
  MajorPreparation SourceFrame ParameterContextBridge FlatPosDeriv FieldWalkFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NormalSourceFrames.
Import BlockInstallation BlockPositivity OpenSyntaxFacts MajorPreparation SourceFrame FlatPositivity ConstructorFieldWalk.
Lemma rebuilt_leaves:forall d a b nf tail,
  Frame d(EForall a b)->Frame(S d)tail->LeavesSub nf a->
  LeavesSub tail(instantiate1 b(EFVar d a)0)->
  LeavesSub(EForall nf(abstract1 tail d 0))(EForall a b).
Proof.
  intros d a b nf tail hf ht hn hl leaf hleaf;apply in_app_iff in hleaf as[hleaf|hleaf];apply in_app_iff.
  - left;exact(hn leaf hleaf).
  - destruct(abstract_leaves tail d 0 leaf(proj1 ht)hleaf)as[hraw hne].
    destruct(instantiate_leaves b(EFVar d a)0 leaf(hl leaf hraw))as[hb|ha];[right;exact hb|].
    cbn[fvarLeaves]in ha;destruct ha as[he|ha];[subst leaf;contradiction|left;exact ha].
Qed.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(prog:list NestHole).
Hypothesis whnf:forall d e out,opWhnf ops env d e=ret out->Frame d e->Frame d out /\LeavesSub out e.
Theorem flat:forall d kb e kind nf,FlatD ops env ctx prog d kb e kind nf->Frame d e->Frame d nf /\LeavesSub nf e.
Proof.
  intros d kb e kind nf hd;induction hd;intro hf.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[exact(whnf _ _ _ H hf)|split;[exact hf|apply leaves_sub_refl]].
  - destruct(whnf _ _ _ H hf)as[hpi hsub].
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ hpi)as[ha[hb[hbv hbl]]].
    destruct(IHhd(frame_open _ _ _ ha hb hbv hbl))as[hn hleaves].
    split;[exact(frame_inferred_pi dep a nf ha hn)|].
    eapply leaves_sub_trans;[exact(rebuilt_leaves dep a b a nf hpi hn(leaves_sub_refl a)hleaves)|exact hsub].
  - exact(whnf _ _ _ H hf).
Qed.
Theorem fields:forall n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->Frame d e->
  Frame d(closeTelescope nds d rest) /\LeavesSub(closeTelescope nds d rest)e.
Proof.
  intros n d e kinds ads nds rest hd;induction hd;intro hf;[split;[exact hf|apply leaves_sub_refl]|].
  destruct(ParameterContextBridge.frame_pi_parts _ _ _ hf)as[ha[hb[hbv hbl]]].
  destruct(flat _ _ _ _ _ H ha)as[hn hna].
  destruct(IHhd(frame_open _ _ _ ha hb hbv hbl))as[ht hts].
  cbn[closeTelescope];split;[apply frame_inferred_pi;assumption|exact(rebuilt_leaves dep a b nf _ hf ht hna hts)].
Qed.
End Walk.
End NormalSourceFrames.
Print Assumptions NormalSourceFrames.fields.
