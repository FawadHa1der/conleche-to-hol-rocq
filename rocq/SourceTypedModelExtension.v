(** Pointwise typed readings and fitted telescope payloads survive model
    extension. This uses old well-denotation; it does not transport a
    checker service quantified over arbitrary contexts in the new model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics OpenTyping FlatPosMono
  HoleMono SourceRawTelescope SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedModelExtension.
Section Extension.
Context{V:Type}{ST:SetTheory V}.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Theorem typed:forall phi rho e,WellDenoted cval env phi rho e->IsTy(interp cval env phi rho e)->
  WellDenoted nextval next phi rho e /\IsTy(interp nextval next phi rho e) /\
  interp nextval next phi rho e=interp cval env phi rho e.
Proof.
  intros phi rho e denoted type;destruct(SourceModelExtension.denotation env cval next nextval growth e phi rho denoted)as[equal ready].
  split;[exact ready|rewrite equal;auto].
Qed.
Theorem type_at:forall phi rho d e,FlatPositivityMono.TypeAt cval env phi rho d e->
  FlatPositivityMono.TypeAt nextval next phi rho d e /\
  interp nextval next phi rho(OpenTyping.readAt d e)=interp cval env phi rho(OpenTyping.readAt d e).
Proof. intros phi rho d e[denoted type];destruct(typed phi rho _ denoted type)as[ready[graded equal]];exact(conj(conj ready graded)equal). Qed.
Theorem member:forall phi rho e x,WellDenoted cval env phi rho e->x ∈ˢ interp cval env phi rho e->
  x ∈ˢ interp nextval next phi rho e.
Proof.
  intros phi rho e x denoted inside;rewrite(proj1(SourceModelExtension.denotation env cval next nextval growth e phi rho denoted));exact inside.
Qed.
Theorem good:forall phi fields rho,SourceRawTelescope.Good cval env phi fields rho->
  SourceRawTelescope.Good nextval next phi fields rho.
Proof.
  intros phi fields;induction fields as[|field fields ih];intros rho checked;[exact I|].
  destruct checked as[denoted[type tail]].
  destruct(typed phi rho field denoted type)as[ready[graded equal]].
  split;[exact ready|split;[exact graded|intros x inside;apply ih,tail;rewrite <-equal;exact inside]].
Qed.
Theorem fit:forall phi fields rho,SourceRawTelescope.Good cval env phi fields rho->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho fields xs<->HoleMonotonicity.SpineFit nextval next phi rho fields xs.
Proof.
  intros phi fields;induction fields as[|field fields ih];intros rho checked[|x xs];
    cbn[HoleMonotonicity.SpineFit];try reflexivity.
  destruct checked as[denoted[type tail]].
  pose proof(proj1(SourceModelExtension.denotation env cval next nextval growth field phi rho denoted))as equal.
  rewrite equal;split;intros[inside rest];split;[exact inside| |exact inside|].
  - apply(proj1(ih(push x rho)(tail x inside)xs));exact rest.
  - apply(proj2(ih(push x rho)(tail x inside)xs));exact rest.
Qed.
Theorem selected:forall phi fields rho xs,
  SourceRawTelescope.Good cval env phi fields rho->HoleMonotonicity.SpineFit cval env phi rho fields xs->
  forall i field x,nth_error fields i=Some field->nth_error xs i=Some x->
  let frame:=HoleMonotonicity.consList(firstn i xs)rho in
  WellDenoted nextval next phi frame field /\IsTy(interp nextval next phi frame field) /\
  x ∈ˢ interp nextval next phi frame field /\
  interp nextval next phi frame field=interp cval env phi frame field.
Proof.
  intros phi fields rho xs checked fitted i field x chosen value frame.
  destruct(SourceRawTelescope.selected cval env phi fields rho xs checked fitted i field x chosen value)as[denoted[type inside]].
  destruct(typed phi frame field denoted type)as[ready[graded equal]].
  split;[exact ready|split;[exact graded|rewrite equal;auto]].
Qed.
End Extension.
End SourceTypedModelExtension.
Print Assumptions SourceTypedModelExtension.type_at.
Print Assumptions SourceTypedModelExtension.fit.
