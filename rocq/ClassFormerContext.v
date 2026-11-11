(** Installed former values satisfy the class match's appended holes.
    Both the hole values and their types come from actual declaration
    lookup; the environment model discharges their membership. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck OpenTyping HoleMono FlatPosMono SourceConstants SourceLevelSupport SourceVariableBindings
  SourceHoleSatisfaction ClassAbstractionReading.
Import ListNotations.
Unset Implicit Arguments.
Module ClassFormerContext.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Definition Entry env lps n ty:=exists ci,Env_find env n=Some ci /\cv_lparams(toConstantVal ci)=lps /\
  cv_type(toConstantVal ci)=ty /\SourceConstants.ClosedWithParams lps ty.
Definition Signatures env lps names tys:=Forall2(Entry env lps)names tys.
Lemma entry_at:forall env lps names tys,Signatures env lps names tys->forall j ty,
  nth_error tys j=Some ty->exists n,nth_error names j=Some n /\Entry env lps n ty.
Proof.
  intros env lps names tys signatures;induction signatures;intros[|j]ty found;try discriminate.
  - inversion found;subst;exists x;auto.
  - destruct(IHsignatures j ty found)as[n[name entry]];exists n;auto.
Qed.
Lemma lengths:forall env lps names tys,Signatures env lps names tys->length names=length tys.
Proof. intros env lps names tys signatures;induction signatures;cbn;auto. Qed.
Theorem closed:forall env lps names tys,Signatures env lps names tys->
  Forall(fun ty=>hasFvar ty=false /\bvarBound ty=0)tys.
Proof.
  intros env lps names tys signatures;induction signatures;constructor;[|exact IHsignatures].
  destruct H as[ci[found[params[type[declared rest]]]]];exact rest.
Qed.
Section Context.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(lps:list Name)(names:list Name)(tys:list Expr).
Local Abbreviation cval:=(em_cval model).
Variable signatures:Signatures env lps names tys.
Definition values rho:=map(fun n=>interp cval env phi rho(EConst n(map LParam lps)))names.
Lemma value_at:forall rho j n,nth_error names j=Some n->
  nth j(values rho)pt=interp cval env phi rho(EConst n(map LParam lps)).
Proof. intros rho j n found;apply nth_error_nth;unfold values;rewrite nth_error_map,found;reflexivity. Qed.
Theorem named:forall rho n j,InductiveBlocks.findNameIdx names n=Some j->
  j<length tys /\interp cval env phi rho(EConst n(map LParam lps))=nth j(values rho)pt.
Proof.
  intros rho n j found;apply InductiveBlocks.findNameIdx_sound in found;split.
  - rewrite <-(lengths env lps names tys signatures);apply nth_error_Some;rewrite found;discriminate.
  - symmetry;exact(value_at rho j n found).
Qed.
Theorem satisfied:forall vars rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  Sat cval env phi(SourceVariableBindings.ContextOf(vars++targetHoles tys(length vars)))
    (HoleMonotonicity.consList(values rho)rho).
Proof.
  intros vars rho sat;apply SourceHoleSatisfaction.append.
  - unfold values,targetHoles;rewrite !length_map,length_seq;exact(lengths env lps names tys signatures).
  - exact sat.
  - intros j h found.
    assert(bound:j<length tys).
    { assert(j<length(targetHoles tys(length vars)))by(apply nth_error_Some;rewrite found;discriminate).
      unfold targetHoles in H;rewrite length_map,length_seq in H;exact H. }
    pose proof(nth_error_nth _ _ BlockRecursors.defaultExpr found)as equal.
    rewrite ClassAbstractionReading.hole_nth in equal by exact bound;subst h.
    set(ty:=nth j tys BlockRecursors.defaultExpr).
    destruct(entry_at env lps names tys signatures j ty ltac:(apply nth_error_nth';exact bound))as[n[name entry]].
    destruct entry as[ci[lookup[params[type scoped]]]].
    exists ty;split;[reflexivity|split].
    + apply SourceConstants.closed_frame;exact(proj1(proj2 scoped))||exact(proj2(proj2 scoped)).
    + unfold TypeAt,readAt;rewrite closeN_of_no_fvar by exact(proj1(proj2 scoped)).
      destruct(@em_type_ok V ST env model n ci lookup phi rho(map LParam lps)
        ltac:(rewrite params,length_map;reflexivity))as[denoted[graded member]].
      rewrite params,type,SourceLevelSupport.identity in denoted,graded,member by exact(proj1 scoped).
      split;[exact(conj denoted graded)|rewrite(value_at rho j n name);exact member].
Qed.
End Context.
End ClassFormerContext.
Print Assumptions ClassFormerContext.satisfied.
