(** A fitting prefix of an actually well-denoted Pi telescope extends a
    satisfied context. Together with SatisfiedSpine this connects the
    explicit parameter fits of installed values to the Sat premises in
    recorded source LFP clauses. No interpretation of unbound fvars or
    equality of Pi values is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module FittedContext.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Context.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem prefix:forall n T fs tail,B.stripPis n T=Some(fs,tail)->forall gamma rho xs,
  Sat cval env phi gamma rho->WellDenoted cval env phi rho T->
  HM.SpineFit cval env phi rho fs xs->Sat cval env phi(rev fs++gamma)(HM.consList xs rho).
Proof.
  induction n as[|n ih];intros T fs tail hs gamma rho xs hsat htype hfit.
  - cbn[B.stripPis]in hs;inversion hs;subst fs tail.
    destruct xs;[exact hsat|contradiction].
  - destruct T;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n T2)as[[more rest]|]eqn:ht;try discriminate;inversion hs;subst fs rest.
    destruct xs as[|x xs];[contradiction|].
    cbn[HM.SpineFit]in hfit;destruct hfit as[hx hxs].
    cbn[WellDenoted]in htype;destruct htype as[hwA[hA[hwB hB]]].
    assert(hctx:Sat cval env phi(T1::gamma)(push x rho)).
    { apply Sat_cons;split;[exact hsat|split;[exact hwA|split;[exact hA|exact hx]]]. }
    cbn[rev HM.consList];rewrite <-app_assoc;cbn[List.app].
    exact(ih T2 more tail ht(T1::gamma)(push x rho)xs hctx(hwB x hx)hxs).
Qed.
Theorem closed:forall n T fs tail,B.stripPis n T=Some(fs,tail)->forall rho xs,
  WellDenoted cval env phi rho T->HM.SpineFit cval env phi rho fs xs->
  Sat cval env phi(rev fs)(HM.consList xs rho).
Proof.
  intros n T fs tail hs rho xs ht hf.
  pose proof(prefix n T fs tail hs[]rho xs I ht hf)as h;rewrite app_nil_r in h;exact h.
Qed.
End Context.
End FittedContext.
Print Assumptions FittedContext.closed.
