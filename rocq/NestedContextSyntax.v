(** Changing only the inductive lookup table preserves exact read-back,
    stored constructor records, opened paths and annotated stack variables.
    The latter uses the proved equality of inductive declaration views. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedContextReindex
  SourceNodeReadback SourceStackBindings NestedFieldLeaf.
Import ListNotations.
Unset Implicit Arguments.
Module NestedContextSyntax.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Syntax.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Theorem readback:forall prog e,SourceNodeReadback.readback ctx prog e=SourceNodeReadback.readback next prog e.
Proof. intros;unfold SourceNodeReadback.readback;rewrite(NestedContextReindex.hole_image ctx find);reflexivity. Qed.
Theorem image:forall prog,SourceNodeReadback.image ctx prog=SourceNodeReadback.image next prog.
Proof.
  intros;unfold SourceNodeReadback.image;rewrite(NestedContextReindex.hole_image ctx find);reflexivity.
Qed.
Theorem record:forall prog hi us ds cv fields res,
  nestCtorNf ctx prog hi us ds cv fields res=nestCtorNf next prog hi us ds cv fields res.
Proof. apply NestedContextReindex.ctor_record. Qed.
Theorem path:forall prog d nf fields leaf,
  NestedFieldLeaf.Path ctx prog d nf fields leaf<->NestedFieldLeaf.Path next prog d nf fields leaf.
Proof.
  intros;split;intro walked;induction walked;[constructor| |constructor|];
    eapply NestedFieldLeaf.pi_path;assumption.
Qed.
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(find n).
Theorem hole_type:forall h,SourceStackBindings.holeType ctx h=SourceStackBindings.holeType next h.
Proof.
  intro h;pose proof(inds(keyName(holeKey h)))as same;unfold NestedContextReindex.indView in same.
  unfold SourceStackBindings.holeType;cbn[NestedContextReindex.withFind ctxFind].
  destruct(ctxFind ctx(keyName(holeKey h)))as[ci|];[destruct ci|];
    destruct(find(keyName(holeKey h)))as[ci'|];try destruct ci';try discriminate;try reflexivity;
    inversion same;subst;reflexivity.
Qed.
Theorem stack:forall hs hi,SourceStackBindings.extend ctx hi hs=SourceStackBindings.extend next hi hs.
Proof. intro hs;induction hs;intro hi;cbn[SourceStackBindings.extend];[reflexivity|rewrite hole_type,IHhs;reflexivity]. Qed.
Theorem variables:forall root prog,SourceStackBindings.vars ctx root prog=SourceStackBindings.vars next root prog.
Proof. intros;unfold SourceStackBindings.vars;rewrite stack;reflexivity. Qed.
End Syntax.
End NestedContextSyntax.
Print Assumptions NestedContextSyntax.variables.
