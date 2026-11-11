(** Typed transport from retained fields to the original opened domains
    of the full positivity telescope, under its actual source context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono FlatTeleAcc NormalTelescopeDomains
  NestedPosDeriv SourceClaims SourceFramedReading SourceNestedReading SourceNestedTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedTypedDomains.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono NestedPositivity.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cv:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Definition Domains j:=match j with
  |tele prog base nf offset cur kinds fields res=>forall vars tail,
    openPisAtFvars nf cur(base+offset)=Some(vars,tail)->forall rho,
    SourceFramedReading.At env model phi rho(base+offset)cur->
    NormalTelescopeDomains.TypedReads cv env phi rho rho
      (FlatTelescopeAccessibility.readFields(base+offset)fields)
      (FlatTelescopeAccessibility.readFields(base+offset)(map fvarTypeD vars))
  |_=>True end.
Theorem domains:forall j ts,PosD ops env ctx j ts->Domains j.
Proof.
  intros j ts deriv;induction deriv;cbn[Domains];try exact I.
  - intros vars tail run rho reading;cbn[openPisAtFvars]in run;inversion run;exact I.
  - intros vars tail run rho reading;cbn[openPisAtFvars]in run.
    destruct(openPisAtFvars nf(instantiate1 b(EFVar(base+j)a)0)(S(base+j)))
      as[[openedVars last]|]eqn:opened;[|discriminate].
    inversion run;subst vars tail;cbn[map fvarTypeD FlatTelescopeAccessibility.readFields NormalTelescopeDomains.TypedReads].
    pose proof(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho
      (SourceNestedTelescope.domain C M H env model phi rho(base+j)a b reading)))as equal.
    split;[exact equal|].
    intros x member;change(x ∈ˢ interp cv env phi rho(readAt(base+j)nd))in member;rewrite <-equal in member.
    replace(S(base+j))with(base+S j)in opened|-*by lia.
    eapply IHderiv2;[exact opened|].
    replace(base+S j)with(S(base+j))by lia.
    exact(SourceFramedReading.at_open env model phi rho(base+j)a b x reading member).
Qed.
End Reading.
End SourceNestedTypedDomains.
Print Assumptions SourceNestedTypedDomains.domains.
