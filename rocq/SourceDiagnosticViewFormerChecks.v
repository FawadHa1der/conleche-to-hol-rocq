(** Former telescope normalization and agreement execute identically at
    equal reads and equal block operations, including every failure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticBlockOps BlockParts SourceIndex SourceDiagnosticBlockFormers SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewFormerChecks.
Import SourceDiagnosticBlockFormers SourceDiagnosticPointwise.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.Ops)(a b:SourceIndex.Indexed).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem constant cv:Same(checkConstantVal p a cv)(checkConstantVal q b cv).
Proof.
 unfold checkConstantVal;rewrite Read,(SourceDiagnosticViewGuards.resolve a b Read).
 do 7(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro ty].
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.sort p q Ops)|intro;apply reflexive].
Qed.
Theorem telescope n:forall i e,Same(whnfTelescope p a i n e)(whnfTelescope q b i n e).
Proof.
 induction n as[|n IH];intros;cbn[whnfTelescope];apply bind_same;
 [apply(SourceDiagnosticViewBlockOps.normal p q Ops)|intro e';destruct e';apply reflexive|
 apply(SourceDiagnosticViewBlockOps.normal p q Ops)|intro e';destruct e';try apply reflexive].
 apply bind_same;[apply IH|intro;apply reflexive].
Qed.
Theorem sum cv n cv0:Same(checkSumTele p a cv n cv0)(checkSumTele q b cv n cv0).
Proof.
 unfold checkSumTele;destruct(InductiveBlocks.stripPis n(cv_type cv0))as[[ds e]|];
 [destruct e|];try apply reflexive.
 all: apply bind_same;[apply telescope|intro];apply bind_same;[apply constant|intro;apply reflexive].
Qed.
Theorem block np ms:Same(checkBlockTele p a np ms)(checkBlockTele q b np ms).
Proof.
 unfold checkBlockTele;apply bind_same;[apply constant|intro];apply bind_same;[apply sum|intro];apply reflexive.
Qed.
Theorem blocks np members:Same(checkBlockTeles p a np members)(checkBlockTeles q b np members).
Proof.
 induction members as[|ms rest IH];[apply reflexive|].
 cbn[checkBlockTeles];apply bind_same;[apply block|intro];apply bind_same;[exact IH|intro;apply reflexive].
Qed.
Theorem domains kind indexText mismatchText off fvs doms n:Same(checkDomsAt p a kind indexText mismatchText off fvs doms n)(checkDomsAt q b kind indexText mismatchText off fvs doms n).
Proof.
 induction n;[apply reflexive|].
 cbn[checkDomsAt];do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.equal p q Ops)|intro].
 apply bind_same;[apply reflexive|intro;exact IHn].
Qed.
Theorem agree np cv0 s0 cvs:Same(checkBlockAgree p a np cv0 s0 cvs)(checkBlockAgree q b np cv0 s0 cvs).
Proof.
 induction cvs as[|[cv s]rest IH];[apply reflexive|].
 cbn[checkBlockAgree];do 3(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply domains|intro].
 do 2(apply bind_same;[apply reflexive|intro]);exact IH.
Qed.
End Ops.
End SourceDiagnosticViewFormerChecks.
Print Assumptions SourceDiagnosticViewFormerChecks.blocks.
Print Assumptions SourceDiagnosticViewFormerChecks.agree.
