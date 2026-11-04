(** Opening a source telescope builds its canonical exact variable
    bindings. Each annotation is checked at its creation depth and retains
    only earlier source variables. This is pure syntax; it introduces no
    model or grading assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenTyping MajorPreparation SourceFrame SourceConstants
  ParameterContextBridge SourceVariableBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOpenBindings.
Import BlockInstallation BlockPositivity OpenTyping MajorPreparation SourceFrame SourceVariableBindings.
Definition Bound vars:=forall i x,nth_error vars i=Some x->exists ty,
  x=EFVar i ty /\Frame i ty /\Known vars ty.
Lemma snoc:forall vars ty,Bound vars->Frame(length vars)ty->Known vars ty->Bound(vars++[EFVar(length vars)ty]).
Proof.
  intros vars ty hb hf hk i x hx;destruct(Nat.lt_ge_cases i(length vars))as[hi|hi].
  - rewrite nth_error_app1 in hx by exact hi;destruct(hb i x hx)as[t[he[hft hkt]]];exists t;split;[exact he|split;[exact hft|]].
    apply known_append;exact hkt.
  - assert(i=length vars).
    { assert(i<length(vars++[EFVar(length vars)ty]))by(apply nth_error_Some;rewrite hx;discriminate).
      rewrite length_app in H;cbn[length]in H;lia. }
    subst i;rewrite nth_error_app2 in hx by lia;rewrite Nat.sub_diag in hx;inversion hx;subst x.
    exists ty;split;[reflexivity|split;[exact hf|apply known_append;exact hk]].
Qed.
Lemma self:forall vars,Bound vars->forall x,In x vars->Known vars x.
Proof.
  intros vars hb x hx;apply In_nth_error in hx as[i hi];destruct(hb i x hi)as[ty[he[hf hk]]];subst x;apply known_fvar;assumption.
Qed.
Lemma append_var:forall vars ty,Known vars ty->Known(vars++[EFVar(length vars)ty])(EFVar(length vars)ty).
Proof.
  intros vars ty hk;apply known_fvar;[rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity|apply known_append;exact hk].
Qed.
Theorem opened:forall n e vars fvs tail,
  openPisAtFvars n e(length vars)=Some(fvs,tail)->Bound vars->Frame(length vars)e->Known vars e->
  Bound(vars++fvs) /\Frame(length vars+n)tail /\Known(vars++fvs)tail.
Proof.
  induction n;intros e vars fvs tail ho hb hf hk.
  - cbn[openPisAtFvars]in ho;inversion ho;subst;rewrite app_nil_r,Nat.add_0_r;auto.
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar(length vars)e1)0)(S(length vars)))as[[vs rest]|]eqn:hh;try discriminate;
      inversion ho;subst fvs tail.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ hf)as[hA[hwB[hbB hlB]]].
    change(Known vars(EApp e1 e2))in hk;apply known_app in hk as[hkA hkB].
    assert(hnext:Frame(length(vars++[EFVar(length vars)e1]))(instantiate1 e2(EFVar(length vars)e1)0)).
    { rewrite length_app;cbn[length];replace(length vars+1)with(S(length vars))by lia;apply frame_open;assumption. }
    assert(hopen:openPisAtFvars n(instantiate1 e2(EFVar(length vars)e1)0)(length(vars++[EFVar(length vars)e1]))=Some(vs,rest)).
    { rewrite length_app;cbn[length];replace(length vars+1)with(S(length vars))by lia;exact hh. }
    destruct(IHn _ _ _ _ hopen(snoc vars e1 hb hA hkA)hnext
      (known_instantiate _ _ _ _ (known_append vars _ e2 hkB)(append_var vars e1 hkA)))as[hbound[hframe hknown]].
    rewrite <-app_assoc in hbound,hknown;cbn[List.app]in hbound,hknown.
    split;[exact hbound|split;[|exact hknown]].
    rewrite length_app in hframe;cbn[length]in hframe;replace(length vars+1+n)with(length vars+S n)in hframe by lia;exact hframe.
Qed.
Theorem closed:forall n e fvs tail,hasFvar e=false->bvarBound e=0->
  openPisAtFvars n e 0=Some(fvs,tail)->Bound fvs /\Frame n tail /\Known fvs tail.
Proof.
  intros n e fvs tail hc hb ho;exact(opened n e[]fvs tail ho ltac:(intros[|i]x hx;discriminate)
    (SourceConstants.closed_frame 0 e hc hb)ltac:(intros i ty hi;rewrite(SourceConstants.closed_leaves e hc)in hi;contradiction)).
Qed.
End SourceOpenBindings.
Print Assumptions SourceOpenBindings.closed.
