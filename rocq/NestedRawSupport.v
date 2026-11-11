(** Raw resolution propagates through the full positivity derivation.
    This is syntactic preservation, independent of semantic reduction and
    valid for ordinary, recursive, cached and fresh container branches. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv
  OpenSyntaxFacts SourceResolveSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRawSupport.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Derivation.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->constsResolve env e=true->constsResolve env nf=true.
Definition Result j:=match j with
 |field _ _ _ e _ nf=>constsResolve env e=true->constsResolve env nf=true
 |tele _ _ _ _ e _ fields res=>constsResolve env e=true->
   Forall(fun a=>constsResolve env a=true)fields/\constsResolve env res=true
 |_=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result];try exact I.
  - intro he;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[eapply normal;eassumption|exact he].
  - intro he;pose proof(normal _ _ _ H he)as hw;cbn[constsResolve]in hw|-*;apply andb_true_iff in hw as[ha hb].
    rewrite ha;apply SourceResolveSyntax.abstract,IHderiv;apply OpenSyntaxFacts.instantiate1_resolves;[exact hb|exact ha].
  - intros he;eapply normal;eassumption.
  - intros he;eapply normal;eassumption.
  - intros he;eapply normal;eassumption.
  - intros he;eapply normal;eassumption.
  - intro he;split;[constructor|exact he].
  - intro he;cbn[constsResolve]in he;apply andb_true_iff in he as[ha hb].
    destruct(IHderiv2(OpenSyntaxFacts.instantiate1_resolves env b(EFVar(base+j)a)0 hb ha))as[field_free result_free].
    split;[constructor;[apply IHderiv1;exact ha|exact field_free]|exact result_free].
Qed.
End Derivation.
End NestedRawSupport.
Print Assumptions NestedRawSupport.derived.
