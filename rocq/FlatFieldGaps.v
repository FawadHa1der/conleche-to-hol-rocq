(** Retained positivity normal forms preserve every absent member slot.
    The only operation facts are syntactic frame and gap preservation,
    both already proved for the complete source knot. No type interpretation
    or temporary environment soundness is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity MajorPreparation SourceFrame
  ParameterContextBridge FlatPosDeriv FieldWalkFacts HoleGapPreservation.
Import ListNotations.
Unset Implicit Arguments.
Module FlatFieldGaps.
Import BlockInstallation BlockPositivity MajorPreparation SourceFrame HoleGapPreservation.
Lemma gap_parts:forall p a b,Gap p(EForall a b)->Gap p a /\Gap p b.
Proof. intros p a b h;split;[exact(gap_left p a b h)|exact(gap_right p a b h)]. Qed.
Lemma gap_instantiate:forall e v k p,Gap p e->Gap p v->Gap p(instantiate1 e v k).
Proof. intros e v k p he hv i ty hi;destruct(instantiate_leaves e v k(i,ty)hi)as[hh|hh];[exact(he i ty hh)|exact(hv i ty hh)]. Qed.
Lemma gap_fvar:forall p d a,p<>d->Gap p a->Gap p(EFVar d a).
Proof. intros p d a hd ha i ty[he|hi];[inversion he;subst;congruence|exact(ha i ty hi)]. Qed.
Lemma gap_abstract:forall e p d k,Gap p e->Gap p(abstract1 e d k).
Proof.
  induction e;intros p d k hg;cbn[abstract1];try exact hg.
  - destruct(n =? d);[intros i ty hi;contradiction|exact hg].
  - intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(IHe1 p d k(gap_left _ _ _ hg)i ty hi)|exact(IHe2 p d k(gap_right _ _ _ hg)i ty hi)].
  - intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(IHe1 p d k(gap_left _ _ _ hg)i ty hi)|exact(IHe2 p d(S k)(gap_right _ _ _ hg)i ty hi)].
  - intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(IHe1 p d k(gap_left _ _ _ hg)i ty hi)|exact(IHe2 p d(S k)(gap_right _ _ _ hg)i ty hi)].
  - change(Gap p(EApp e1(EApp e2 e3)))in hg;intros i ty hi;cbn[fvarLeaves]in hi;repeat rewrite in_app_iff in hi;destruct hi as[hi|[hi|hi]].
    + exact(IHe1 p d k(gap_left _ _ _ hg)i ty hi).
    + exact(IHe2 p d k(gap_left _ _ _(gap_right _ _ _ hg))i ty hi).
    + exact(IHe3 p d(S k)(gap_right _ _ _(gap_right _ _ _ hg))i ty hi).
  - apply IHe;exact hg.
Qed.
Fixpoint PrefixGaps n p e:Prop:=match n with
  |0=>True|S n=>match e with EForall a b=>Gap p a /\PrefixGaps n p b|_=>False end end.
Theorem strip_gaps:forall n e fs body p,InductiveBlocks.stripPis n e=Some(fs,body)->Forall(Gap p)fs->PrefixGaps n p e.
Proof.
  induction n;intros e fs body p hr hf;[exact I|].
  destruct e;try discriminate;cbn[InductiveBlocks.stripPis]in hr;destruct(InductiveBlocks.stripPis n e2)as[[xs z]|]eqn:hz;try discriminate.
  inversion hr;subst;inversion hf;subst;split;[assumption|eapply IHn;eassumption].
Qed.
Theorem prefix_instantiate:forall n e p v k,PrefixGaps n p e->Gap p v->PrefixGaps n p(instantiate1 e v k).
Proof.
  induction n;intros e p v k he hv;[exact I|].
  destruct e;try contradiction;destruct he as[ha hb];split;[apply gap_instantiate;assumption|apply IHn;assumption].
Qed.
Section Walker.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(prog:list NestHole).
Hypothesis whnf_frame:forall d e nf,Frame d e->opWhnf ops env d e=ret nf->Frame d nf.
Hypothesis whnf_gap:forall p d e nf,p<d->Gap p e->Frame d e->opWhnf ops env d e=ret nf->Gap p nf.
Theorem flat_frame:forall d kb e kind nf,FlatPositivity.FlatD ops env ctx prog d kb e kind nf->
  Frame d e->Frame d nf.
Proof.
  intros d kb e kind nf hd;induction hd;intro hf.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[eapply whnf_frame;eassumption|exact hf].
  - pose proof(whnf_frame _ _ _ hf H)as hw;destruct(ParameterContextBridge.frame_pi_parts _ _ _ hw)as[hA[hwB[hbB hlB]]].
    apply frame_inferred_pi;[exact hA|apply IHhd;apply frame_open;assumption].
  - eapply whnf_frame;eassumption.
Qed.
Theorem flat:forall d kb e kind nf,FlatPositivity.FlatD ops env ctx prog d kb e kind nf->forall p,
  p<d->Gap p e->Frame d e->Gap p nf /\Frame d nf.
Proof.
  intros d kb e kind nf hd;induction hd;intros p hp hg hf.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[split;[eapply whnf_gap|eapply whnf_frame];eassumption|auto].
  - pose proof(whnf_frame _ _ _ hf H)as hw;pose proof(whnf_gap _ _ _ _ hp hg hf H)as hgw.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ hw)as[hA[hwB[hbB hlB]]].
    destruct(gap_parts _ _ _ hgw)as[hga hgb].
    destruct(IHhd p ltac:(lia)(gap_instantiate _ _ _ p hgb(gap_fvar p dep a ltac:(lia)hga))
      (frame_open dep a b hA hwB hbB hlB))as[hgn hfn].
    split;[intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(hga i ty hi)|exact(gap_abstract nf p dep 0 hgn i ty hi)]|apply frame_inferred_pi;assumption].
  - split;[eapply whnf_gap|eapply whnf_frame];eassumption.
Qed.
Theorem fields:forall n d e kinds ads nds rest,ConstructorFieldWalk.FieldsD ops env ctx prog n d e kinds ads nds rest->forall p,
  p<d->PrefixGaps n p e->Frame d e->Forall(Gap p)ads /\Forall(Gap p)nds.
Proof.
  intros n d e kinds ads nds rest hd;induction hd;intros p hp hg hf;[split;constructor|].
  destruct hg as[ha hb];destruct(ParameterContextBridge.frame_pi_parts _ _ _ hf)as[hA[hwB[hbB hlB]]].
  destruct(flat _ _ _ _ _ H p hp ha hA)as[hn hfn].
  destruct(IHhd p ltac:(lia)(prefix_instantiate n b p(EFVar dep a)0 hb(gap_fvar p dep a ltac:(lia)ha))
    (frame_open dep a b hA hwB hbB hlB))as[has hns];split;constructor;assumption.
Qed.
Fixpoint Frames d fs:Prop:=match fs with []=>True|a::fs=>Frame d a /\Frames(S d)fs end.
Theorem fields_frames:forall n d e kinds ads nds rest,ConstructorFieldWalk.FieldsD ops env ctx prog n d e kinds ads nds rest->
  Frame d e->Frames d nds /\Frame(d+n)rest.
Proof.
  intros n d e kinds ads nds rest hd;induction hd;intro hf.
  - rewrite Nat.add_0_r;split;[exact I|exact hf].
  - destruct(ParameterContextBridge.frame_pi_parts _ _ _ hf)as[hA[hwB[hbB hlB]]].
    destruct(IHhd(frame_open dep a b hA hwB hbB hlB))as[hfs hr].
    split;[split;[eapply flat_frame;eassumption|exact hfs]|replace(dep+S n)with(S dep+n)by lia;exact hr].
Qed.
End Walker.
End FlatFieldGaps.
Print Assumptions FlatFieldGaps.fields.
