(** Independent group annotations can be reflected from an extended
    model using their old source typing alone. No raw name-support or
    projection-table reflection is needed for this semantic route. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockPositivity OpenTyping OpenSyntaxFacts FlatPosMono
  FlatTeleAcc FieldInvariants SourceFrame SourceVariableBindings OpenCanonicalContext NestedContextPrefix
  SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndependentContextReflection.
Import BlockPositivity OpenTyping.
Section Reflection.
Context{V:Type}{ST:SetTheory V}.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V)(phi:Name->nat).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Definition Reflect vars:=forall rho,Sat nextval next phi(SourceVariableBindings.ContextOf vars)rho->
  Sat cval env phi(SourceVariableBindings.ContextOf vars)rho.
Lemma prefix:forall vars extra rho,Sat cval env phi(SourceVariableBindings.ContextOf(vars++extra))rho->
  Sat cval env phi(SourceVariableBindings.ContextOf vars)(fun i=>rho(i+length extra)).
Proof.
  intros vars extra rho sat;rewrite OpenCanonicalContext.context_append in sat.
  pose proof(NestedContextPrefix.sat_drop cval env phi _ _ rho sat)as dropped.
  rewrite length_rev,ConstructorFieldInvariants.readFields_length,length_map in dropped;exact dropped.
Qed.
Lemma raised:forall d ty,SourceFrame.Frame d ty->forall more rho,
  FlatPositivityMono.TypeAt cval env phi(fun i=>rho(i+more))d ty->
  FlatPositivityMono.TypeAt cval env phi rho(d+more)ty.
Proof.
  intros d ty framed more rho typed;unfold FlatPositivityMono.TypeAt,readAt in *.
  rewrite(OpenSyntaxFacts.closeN_add ty d more 0)by(first[apply SourceFrame.wscoped_range;exact(proj1 framed)|destruct framed as[_[bounded _]];lia]).
  rewrite WellDenoted_liftN,interp_liftN;exact typed.
Qed.
Theorem append:forall vars holes,Reflect vars->
  (forall j h,nth_error holes j=Some h->exists ty,
    h=EFVar(length vars+j)ty /\SourceFrame.Frame(length vars)ty /\
    forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
      FlatPositivityMono.TypeAt cval env phi rho(length vars)ty)->
  Reflect(vars++holes).
Proof.
  intros vars holes;induction holes using rev_ind;intros reflect types.
  - rewrite app_nil_r;exact reflect.
  - assert(last:nth_error(holes++[x])(length holes)=Some x).
    { rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. }
    destruct(types _ _ last)as[ty[equal[framed typed]]];subst x.
    assert(earlier:Reflect(vars++holes)).
    { apply IHholes;[exact reflect|intros j h found;apply(types j h);rewrite nth_error_app1;
        [exact found|apply nth_error_Some;rewrite found;discriminate]]. }
    rewrite app_assoc;replace(length vars+length holes)with(length(vars++holes))by(apply length_app).
    unfold Reflect;rewrite OpenCanonicalContext.context_snoc.
    intros rho[sat[denoted[grade member]]];pose proof(earlier _ sat)as old_sat.
    pose proof(typed _ (prefix vars holes _ old_sat))as old_typed.
    pose proof(raised(length vars)ty framed(length holes)(shiftE 1 0 rho)old_typed)as full_typed.
    rewrite <-length_app in full_typed;destruct full_typed as[old_denoted old_grade].
    pose proof(proj1(SourceModelExtension.denotation env cval next nextval growth _ phi _ old_denoted))as same.
    cbn[Sat];split;[exact old_sat|split;[exact old_denoted|split;[exact old_grade|rewrite <-same;exact member]]].
Qed.
End Reflection.
End SourceIndependentContextReflection.
Print Assumptions SourceIndependentContextReflection.append.
