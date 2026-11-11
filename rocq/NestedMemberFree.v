(** Full positivity normalization preserves deep member-name absence.
    The one operational premise is the exact name-free whnf theorem;
    the complete PosD induction, including fresh/cached containers, is
    derived here. Canonical crest absence is proved separately from checks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv MemberNameSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedMemberFree.
Import BlockInstallation BlockPositivity NestedPositivity MemberNameSyntax.
Section Derivation.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->occDeep(ctxNames ctx)e=false->occDeep(ctxNames ctx)nf=false.
Definition Result j:=match j with
 |field _ _ _ e _ nf=>occDeep(ctxNames ctx)e=false->occDeep(ctxNames ctx)nf=false
 |tele _ _ _ _ e _ fields res=>occDeep(ctxNames ctx)e=false->
   Forall(fun a=>occDeep(ctxNames ctx)a=false)fields/\occDeep(ctxNames ctx)res=false
 |_=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result];try exact I.
  - intro he;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[eapply normal;eassumption|exact he].
  - intro he;pose proof(normal _ _ _ H he)as hw;cbn[occDeep]in hw|-*;apply orb_false_iff in hw as[ha hb].
    rewrite ha;apply MemberNameSyntax.abstract,IHderiv;apply MemberNameSyntax.instantiate;[exact hb|exact ha].
  - intros he;eapply normal;eassumption.
  - intros he;eapply normal;eassumption.
  - intros he;eapply normal;eassumption.
  - intros he;eapply normal;eassumption.
  - intro he;split;[constructor|exact he].
  - intro he;cbn[occDeep]in he;apply orb_false_iff in he as[ha hb].
    destruct(IHderiv2(MemberNameSyntax.instantiate b(ctxNames ctx)(EFVar(base+j)a)0 hb ha))as[field_free result_free].
    split;[constructor;[apply IHderiv1;exact ha|exact field_free]|exact result_free].
Qed.
End Derivation.
Lemma close_telescope:forall fields names hi body,Forall(fun a=>occDeep names a=false)fields->
  occDeep names body=false->occDeep names(closeTelescope fields hi body)=false.
Proof.
  induction fields;intros names hi body hf hb;[exact hb|inversion hf;subst].
  cbn[closeTelescope occDeep];rewrite H1;apply MemberNameSyntax.abstract;apply IHfields;assumption.
Qed.
End NestedMemberFree.
Print Assumptions NestedMemberFree.derived.
