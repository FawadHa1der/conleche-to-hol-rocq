(** Every member of an accepted mutual block accepts the first member's
    semantic parameter arguments. The source comparison runs, declaration
    scopes and actual stored telescopes supply all structural premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  HoleMono SourceClaims SourceDeclaration FormerCheckFacts ParameterComparison.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedParameterFit.
Import BlockInstallation.
Lemma strip_mkPis:forall fs body,
  InductiveBlocks.stripPis(length fs)(InductiveBlocks.mkPis fs body)=Some(fs,body).
Proof. induction fs;intros;cbn[length InductiveBlocks.mkPis InductiveBlocks.stripPis];[reflexivity|rewrite IHfs;reflexivity]. Qed.
Lemma stored_parameters:forall ops env np ms cv s,
  checkBlockTele ops env np ms=ret(cv,s)->
  InductiveBlocks.stripPis np(cv_type cv)=Some(FormerCheckFacts.parameters np cv,
    InductiveBlocks.mkPis(FormerCheckFacts.indices np cv)(ESort s)).
Proof.
  intros ops env np ms cv s hc;destruct(FormerCheckFacts.checkBlockTele_telescope ops env np ms cv s hc)as[hp[hi ht]].
  rewrite ht;replace np with(length(FormerCheckFacts.parameters np cv))at 1 by exact hp;apply strip_mkPis.
Qed.
Section Accepted.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Let cv:=em_cval m.
Hypothesis defeq_calls:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env m phi d a b.
Hypothesis checked_types:forall c,checkConstantVal ops env c=ret tt->forall rho,
  WellDenoted cv env phi rho(cv_type c) /\ IsTy(interp cv env phi rho(cv_type c)).
Theorem formers:forall np ma a sa mb b sb,
  checkBlockTele ops env np ma=ret(a,sa)->checkBlockTele ops env np mb=ret(b,sb)->
  FormerCheckFacts.ParameterAgreement ops env np a b->forall rho xs,
  (HoleMonotonicity.SpineFit cv env phi rho(FormerCheckFacts.parameters np b)xs<->
   HoleMonotonicity.SpineFit cv env phi rho(FormerCheckFacts.parameters np a)xs).
Proof.
  intros np ma a sa mb b sb ha hb hag rho xs.
  pose proof(proj1(proj2(proj2(checkBlockTele_shape ops env np ma a sa ha))))as hca.
  pose proof(proj1(proj2(proj2(checkBlockTele_shape ops env np mb b sb hb))))as hcb.
  destruct(SourceDeclaration.checked_scope ops env a hca)as[hla[hfa hba]].
  destruct(SourceDeclaration.checked_scope ops env b hcb)as[hlb[hfb hbb]].
  exact(ParameterComparison.agreement_fit env m phi ops defeq_calls np a b _ _ _ _ hag hfa hba hfb hbb
    (checked_types a hca)(checked_types b hcb)(stored_parameters ops env np ma a sa ha)
    (stored_parameters ops env np mb b sb hb)rho xs).
Qed.
Theorem block:forall p isRec env' cvs p' first,
  checkBlockInds ops env p isRec=ret(env',(cvs,p'))->nth_error cvs 0=Some first->
  forall j c,nth_error cvs j=Some c->forall rho xs,
  (HoleMonotonicity.SpineFit cv env phi rho(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)c)xs<->
   HoleMonotonicity.SpineFit cv env phi rho(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)first)xs).
Proof.
  intros p isRec env' cvs p' first hc hf j c hj rho xs.
  destruct(FormerCheckFacts.checkBlockInds_runs ops env p isRec env' cvs p' hc)
    as[ms[members[a[s[qs[hm[ha[hqs[hag[hcs[hp he]]]]]]]]]]].
  subst cvs;cbn[nth_error]in hf;inversion hf;subst first.
  destruct j;[cbn[nth_error]in hj;inversion hj;reflexivity|].
  cbn[nth_error]in hj;rewrite nth_error_map in hj.
  destruct(nth_error qs j)as[[b t]|]eqn:hjt;[|discriminate].
  inversion hj;subst b.
  destruct(FormerCheckFacts.checkBlockTeles_items ops env(InductiveBlocks.bs_nP p)members qs hqs)as[hn hi].
  destruct(hi j c t hjt)as[mt[hmt ht]].
  exact(formers _ ms a s mt c t ha ht
    (proj1(FormerCheckFacts.checkBlockAgree_runs ops env _ a s qs hag c t(nth_error_In qs j hjt)))rho xs).
Qed.
End Accepted.
End AcceptedParameterFit.
Print Assumptions AcceptedParameterFit.block.
