(** Original and retained telescope domains agree at every pair of
    satisfied source contexts, including all nested positivity cases.
    The theorem follows the executed openings rather than recovering
    domains from a Pi value, which would lose proof-valued information. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono FlatTeleAcc NormalTeleAcc
  NestedPosDeriv SourceClaims SourceFramedReading SourceNestedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedDomains.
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
    openPisAtFvars nf cur(base+offset)=Some(vars,tail)->forall r,
    SourceFramedReading.On env model phi r(base+offset)cur->
    NormalTelescopeAccessibility.FieldsEqOn C M H cv env phi r
      (FlatTelescopeAccessibility.readFields(base+offset)(map fvarTypeD vars))
      (FlatTelescopeAccessibility.readFields(base+offset)fields)
  |_=>True end.
Theorem domains:forall j ts,PosD ops env ctx j ts->Domains j.
Proof.
  intros j ts deriv;induction deriv;cbn[Domains];try exact I.
  - intros vars tail run r reading;cbn[openPisAtFvars]in run;inversion run;exact I.
  - intros vars tail run r reading;cbn[openPisAtFvars]in run.
    destruct(openPisAtFvars nf(instantiate1 b(EFVar(base+j)a)0)(S(base+j)))
      as[[openedVars last]|]eqn:opened;[|discriminate].
    inversion run;subst vars tail;cbn[map fvarTypeD FlatTelescopeAccessibility.readFields].
    split.
    + exact(SourceNestedReading.related env model phi ops normal ctx _ _ _ _ _ _ _ deriv1 r
        (SourceFramedReading.domain env model phi r(base+j)a b reading)).
    + replace(S(base+j))with(base+S j)in opened|-*by lia.
      eapply IHderiv2;[exact opened|].
      replace(base+S j)with(S(base+j))by lia.
      exact(SourceFramedReading.open_pi env model phi r(base+j)a b reading).
Qed.
End Reading.
End SourceNestedDomains.
Print Assumptions SourceNestedDomains.domains.
