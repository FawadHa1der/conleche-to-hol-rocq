(** All former and constructor stages preserve successful runs when their
    checker operations refine. This combines finite cached query witnesses. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall ResultRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module BlockStageRefinement.
Import BlockInstallation ResultRefinement.
Module B:=InductiveBlocks.
Section Refinement.
Variables(p q:CheckerOps).
Hypothesis ops:OpsRefines p q.
Theorem constant:forall env cv,Refines(checkConstantVal p env cv)(checkConstantVal q env cv).
Proof. intros;unfold checkConstantVal;steps. Qed.
Theorem telescope:forall env n i e,Refines(whnfTelescope p env i n e)(whnfTelescope q env i n e).
Proof. intros env n;induction n;intros;cbn[whnfTelescope];steps. Qed.
Theorem sum:forall env cv n cv0,Refines(checkSumTele p env cv n cv0)(checkSumTele q env cv n cv0).
Proof. intros;unfold checkSumTele;repeat first[solve[eauto using telescope,constant with refinement]|apply bind_refines;[|intro]|match goal with|-Refines(match ?x with _=>_ end)(match ?x with _=>_ end)=>destruct x end]. Qed.
Theorem tele:forall env np ms,Refines(checkBlockTele p env np ms)(checkBlockTele q env np ms).
Proof. intros;unfold checkBlockTele;repeat first[solve[eauto using constant,sum with refinement]|apply bind_refines;[|intro]|match goal with|-Refines(match ?x with _=>_ end)(match ?x with _=>_ end)=>destruct x end]. Qed.
Theorem teles:forall env np ms,Refines(checkBlockTeles p env np ms)(checkBlockTeles q env np ms).
Proof. intros env np ms;induction ms;cbn[checkBlockTeles];repeat first[solve[eauto using tele with refinement]|apply bind_refines;[|intro]]. Qed.
Theorem domains:forall env kind off fvs doms n,Refines(checkDomsAt p env kind off fvs doms n)(checkDomsAt q env kind off fvs doms n).
Proof. intros env kind off fvs doms n;induction n;cbn[checkDomsAt];steps. Qed.
Theorem agree:forall env np cv0 s0 cvs,Refines(checkBlockAgree p env np cv0 s0 cvs)(checkBlockAgree q env np cv0 s0 cvs).
Proof.
  intros env np cv0 s0 cvs;induction cvs as[|[cv u]cvs ih];cbn[checkBlockAgree];
    unfold checkBlockDomsAt;repeat first[solve[eauto using domains with refinement]|apply bind_refines;[|intro]].
Qed.
Theorem formers:forall env shape rec,Refines(checkBlockInds p env shape rec)(checkBlockInds q env shape rec).
Proof.
  intros;unfold checkBlockInds;destruct(B.bs_members shape);[apply reflexive|].
  apply bind_refines;[apply tele|intros[cv u]].
  apply bind_refines;[apply teles|intro cvs].
  apply bind_refines;[apply agree|intro;apply reflexive].
Qed.
Theorem fields:forall env prop large u np fvs idx n,
  Refines(checkStructFieldSortsI p env prop large u np fvs idx n)(checkStructFieldSortsI q env prop large u np fvs idx n).
Proof. intros env prop large u np fvs idx n;induction n;cbn[checkStructFieldSortsI];steps. Qed.
Theorem constructor:forall env0 env t lps np ni u prop large cv nf cvTa,
  Refines(checkSumCtor p env0 env t lps np ni u prop large cv nf cvTa)(checkSumCtor q env0 env t lps np ni u prop large cv nf cvTa).
Proof.
  intros;unfold checkSumCtor,checkStructDomsAt;repeat first[
    solve[eauto using constant,domains,fields with refinement]|apply bind_refines;[|intro]].
Qed.
Theorem constructors:forall env0 env t lps np ni u prop large cvTa cs,
  Refines(checkSumCtors p env0 env t lps np ni u prop large cvTa cs)(checkSumCtors q env0 env t lps np ni u prop large cvTa cs).
Proof.
  intros env0 env t lps np ni u prop large cvTa cs;induction cs as[|[cv nf]cs ih];cbn[checkSumCtors];
    repeat first[solve[eauto using constructor with refinement]|apply bind_refines;[|intro]].
Qed.
Theorem block:forall env0 env shape ms,Refines(checkBlockCtors p env0 env shape ms)(checkBlockCtors q env0 env shape ms).
Proof.
  intros env0 env shape ms;induction ms as[|[m cv]ms ih];cbn[checkBlockCtors];
    repeat first[solve[eauto using constructors with refinement]|apply bind_refines;[|intro]].
Qed.
Theorem indices:forall env shape ms,Refines(checkBlockIdxSorts p env shape ms)(checkBlockIdxSorts q env shape ms).
Proof.
  intros env shape ms;induction ms as[|[m cv]ms ih];cbn[checkBlockIdxSorts];
    repeat first[solve[eauto using fields with refinement]|apply bind_refines;[|intro]].
Qed.
End Refinement.
End BlockStageRefinement.
Print Assumptions BlockStageRefinement.formers.
Print Assumptions BlockStageRefinement.block.
