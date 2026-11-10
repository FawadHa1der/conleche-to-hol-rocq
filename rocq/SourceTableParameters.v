(** Actual instPisAtLift specialization preserves each raw field domain
    under the evaluated parameter vector, including well-denotation.
    Parameters remain open de Bruijn expressions as in structProjPs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockTail HoleMono
  SourceTableSubstitution SourceTableDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableParameters.
Import UniformBlockInstall.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module D:=SourceTableDomains.
Lemma tail_closed:forall n e fs tail,B.stripPis n e=Some(fs,tail)->hasFvar e=false->hasFvar tail=false.
Proof.
  induction n;intros e fs tail hs hf;cbn[B.stripPis]in hs.
  - inversion hs;subst;exact hf.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst.
    cbn[hasFvar]in hf;apply orb_false_iff in hf as[hA hB];exact(IHn e2 gs tail ht hB).
Qed.
Theorem strip:forall args e result pds body n fs leaf,
  B.stripPis(length args)e=Some(pds,body)->B.stripPis n body=Some(fs,leaf)->
  instPisAtLift args e=Some result->exists gs tail,B.stripPis n result=Some(gs,tail).
Proof.
  induction args as[|a args ih];intros e result pds body n fs leaf hp hf hr.
  - cbn[instPisAtLift]in hr;inversion hr;subst;cbn[B.stripPis]in hp;inversion hp;subst;exists fs,leaf;exact hf.
  - destruct e;try discriminate;cbn[B.stripPis length]in hp.
    destruct(B.stripPis(length args)e2)as[[ps b]|]eqn:ht;try discriminate;inversion hp;subst pds b.
    exact(ih(instantiate1Lift e2 a 0)result(D.substituteFields a 0 ps)(instantiate1Lift body a(length args))
      n(D.substituteFields a(length args)fs)(instantiate1Lift leaf a(length args+n))
      (D.strip_substitute _ _ _ _ ht a 0)(D.strip_substitute _ _ _ _ hf a(length args))hr).
Qed.
Theorem result_closed:forall args e result,instPisAtLift args e=Some result->
  hasFvar e=false->Forall(fun a=>hasFvar a=false)args->hasFvar result=false.
Proof.
  induction args as[|a args ih];intros e result hr he ha.
  - inversion hr;subst;exact he.
  - destruct e;try discriminate;cbn[hasFvar]in he;apply orb_false_iff in he as[hA hB].
    inversion ha as[|a' args' hfa hfas];subst.
    exact(ih(instantiate1Lift e2 a 0)result hr(SourceTableSubstitution.substitute_free e2 a 0 hB hfa)hfas).
Qed.
Section Domains.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem parameters:forall args e pds body n fs leaf result gs tail,
  B.stripPis(length args)e=Some(pds,body)->B.stripPis n body=Some(fs,leaf)->
  instPisAtLift args e=Some result->B.stripPis n result=Some(gs,tail)->
  hasFvar e=false->Forall(fun a=>hasFvar a=false)args->forall rho xs,
  Forall(WellDenoted cval env phi rho)args->
  D.values cval env phi gs rho xs=D.values cval env phi fs(HM.consList(map(interp cval env phi rho)args)rho)xs /\
  (D.Denoted cval env phi gs rho xs<->D.Denoted cval env phi fs(HM.consList(map(interp cval env phi rho)args)rho)xs).
Proof.
  induction args as[|a args ih];intros e pds body n fs leaf result gs tail hp hf hr hg he ha rho xs hw.
  - cbn[instPisAtLift]in hr;inversion hr;subst result;cbn[B.stripPis]in hp;inversion hp;subst pds body.
    rewrite hf in hg;inversion hg;subst;split;reflexivity.
  - destruct e;try discriminate;cbn[B.stripPis length]in hp.
    destruct(B.stripPis(length args)e2)as[[ps b]|]eqn:ht;try discriminate;inversion hp;subst pds b.
    cbn[hasFvar]in he;apply orb_false_iff in he as[hA hB];inversion ha as[|a' args' hfa hfas];subst;
      inversion hw as[|a' args' hwa hwas];subst.
    destruct(ih(instantiate1Lift e2 a 0)(D.substituteFields a 0 ps)(instantiate1Lift body a(length args))
      n(D.substituteFields a(length args)fs)(instantiate1Lift leaf a(length args+n))result gs tail
      (D.strip_substitute _ _ _ _ ht a 0)(D.strip_substitute _ _ _ _ hf a(length args))hr hg
      (SourceTableSubstitution.substitute_free e2 a 0 hB hfa)hfas rho xs hwas)as[values denoted].
    pose proof(D.strip_closed _ _ _ _ hf(tail_closed _ _ _ _ ht hB))as hfs.
    pose proof(D.substituted_values cval env phi fs hfs a hfa(map(interp cval env phi rho)args)rho xs)as hv.
    pose proof(D.substituted_denotation cval env phi fs hfs a hfa(map(interp cval env phi rho)args)rho xs hwa)as hd.
    rewrite length_map in hv,hd;rewrite hv in values;rewrite hd in denoted.
    exact(conj values denoted).
Qed.
End Domains.
End SourceTableParameters.
Print Assumptions SourceTableParameters.parameters.
