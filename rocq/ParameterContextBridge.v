(** Parameter comparison opens the two stored signatures with their own
    annotations. Equal domain readings allow the second opening to use the
    first semantic context; annotation syntax is never identified. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity MajorPreparation
  OpenSyntaxFacts OpenTyping FlatPosMono SourceFrame SourceContext.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterContextBridge.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceContext.
Lemma frame_pi_parts:forall d A B,Frame d(EForall A B)->Frame d A /\ WScoped d B /\ bvarBound B<=1 /\ LeavesBounded B.
Proof.
  intros d A B[hw[hb hl]];apply andb_true_iff in hw as[ha hb'];simpl in hb.
  assert(hal:LeavesBounded A)by(intros l hi;apply hl;apply in_app_iff;left;exact hi).
  assert(hbl:LeavesBounded B)by(intros l hi;apply hl;apply in_app_iff;right;exact hi).
  split;[split;[exact ha|split;[lia|exact hal]]|split;[exact hb'|split;[lia|exact hbl]]].
Qed.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem ctx_open_equal:forall d gamma A A' body,
  CtxOkS cval env phi d gamma A'->CtxOkS cval env phi d gamma body->Frame d A'->LeavesBounded body->
  (forall rho,Sat cval env phi gamma rho->interp cval env phi rho(readAt d A')=interp cval env phi rho(readAt d A))->
  CtxOkS cval env phi(S d)(readAt d A::gamma)(instantiate1 body(EFVar d A')0).
Proof.
  intros d gamma A A' body hA hb[hwA[hbA hlA]]hlb heq.
  pose proof(ctx_weaken cval env phi d gamma A'(readAt d A)hA hlA)as hAw.
  pose proof(ctx_weaken cval env phi d gamma body(readAt d A)hb hlb)as hbw.
  split;[exact(proj1 hAw)|intros i ty hi].
  destruct(instantiate_leaves body(EFVar d A')0(i,ty)hi)as[hi'|hi'];[exact(proj2 hbw i ty hi')|].
  cbn[fvarLeaves]in hi';destruct hi' as[he|hi'];[inversion he;subst i ty|exact(proj2 hAw i ty hi')].
  split;[lia|split;[exact hwA|exists(readAt d A);split]].
  - replace(S d-1-d)with 0 by lia;reflexivity.
  - intros rho hs;rewrite(read_next d A')by(first[apply wscoped_range;exact hwA|exact hbA]).
    rewrite interp_liftN,(heq _ (proj1 hs));replace(S d-1-d)with 0 by lia;reflexivity.
Qed.
Definition FramedType gamma d e:=Frame d e /\ CtxOkS cval env phi d gamma e /\
  forall rho,Sat cval env phi gamma rho->LeavesGr cval env phi d e rho /\ TypeAt cval env phi rho d e.
Lemma domain:forall gamma d A B,FramedType gamma d(EForall A B)->FramedType gamma d A.
Proof.
  intros gamma d A B[hframe[hctx hsem]];split;[exact(proj1(frame_pi_parts d A B hframe))|split].
  - apply(ctx_pi cval env phi)in hctx;exact(proj1 hctx).
  - intros rho hs;destruct(hsem rho hs)as[hg[hw ht]];split.
    + intros i ty hi;apply(hg i ty);apply in_app_iff;left;exact hi.
    + cbn[readAt closeN WellDenoted]in hw;unfold TypeAt;exact(conj(proj1 hw)(proj1(proj2 hw))).
Qed.
Lemma push_eta:forall(rho:nat->V)i,push(rho 0)(shiftE 1 0 rho)i=rho i.
Proof. intros rho[|i];[reflexivity|change(rho(i+1)=rho(S i));rewrite Nat.add_1_r;reflexivity]. Qed.
Theorem open_equal:forall gamma d A A' body,FramedType gamma d(EForall A' body)->
  (forall rho,Sat cval env phi gamma rho->interp cval env phi rho(readAt d A')=interp cval env phi rho(readAt d A))->
  FramedType(readAt d A::gamma)(S d)(instantiate1 body(EFVar d A')0).
Proof.
  intros gamma d A A' body[hframe[hctx hsem]]heq.
  destruct(frame_pi_parts d A' body hframe)as[hA[hwbody[hbbody hlbody]]].
  apply(ctx_pi cval env phi)in hctx as[hcA hcbody].
  split;[exact(frame_open d A' body hA hwbody hbbody hlbody)|split].
  - exact(ctx_open_equal d gamma A A' body hcA hcbody hA hlbody heq).
  - intros rho hs.
    destruct(hsem(shiftE 1 0 rho)(proj1 hs))as[hg[hw ht]].
    assert(hgA:LeavesGr cval env phi d A'(shiftE 1 0 rho))by(intros i ty hi;apply(hg i ty);apply in_app_iff;left;exact hi).
    assert(hgb:LeavesGr cval env phi d body(shiftE 1 0 rho))by(intros i ty hi;apply(hg i ty);apply in_app_iff;right;exact hi).
    cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    assert(hx:rho 0 ∈ˢ interp cval env phi(shiftE 1 0 rho)(readAt d A')).
    { rewrite heq by exact(proj1 hs);exact(proj2(proj2(proj2 hs))). }
    assert(hclosed:readAt(S d)(instantiate1 body(EFVar d A')0)=closeN d 1 body).
    { apply closeN_open_binder;[apply wscoped_range;exact hwbody|exact hbbody]. }
    split.
    + pose proof(leaves_gr_open cval env phi d gamma A' body(shiftE 1 0 rho)(rho 0)hcA hcbody hA hlbody hgA hgb(conj hwa hta))as hnew.
      intros i ty hi;destruct(hnew i ty hi)as[hwty hty];split.
      * eapply WellDenoted_ext;[intro q;symmetry;apply push_eta|exact hwty].
      * rewrite <-(interp_ext cval env phi _ (push_eta rho));exact hty.
    + unfold TypeAt;rewrite hclosed;split.
      * eapply WellDenoted_ext;[intro q;symmetry;apply push_eta|exact(hwb(rho 0)hx)].
      * rewrite <-(interp_ext cval env phi _ (push_eta rho));exact(htb(rho 0)hx).
Qed.
End Contexts.
End ParameterContextBridge.
Print Assumptions ParameterContextBridge.open_equal.
