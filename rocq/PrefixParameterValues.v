(** Parameters used by generated motive/major expressions are exactly the
    first parameter values of the full source prefix, even when the motive
    appears after other motives or minors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatTeleAcc HoleMono CtorReturn FieldInvariants FormerReplacementReading GeneratedPrefixReading GeneratedMajorReading MotiveSlotFacts BlockParts FlatPosMono SpecializedTelescopeDomains GeneratedRecursorTypeReading.
Import ListNotations.
Unset Implicit Arguments.
Module PrefixParameterValues.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Lemma nth_firstn:forall A(n i:nat)(xs:list A)(d:A),i<n->nth i(firstn n xs)d=nth i xs d.
Proof.
  intros A n;induction n;intros i[|x xs]d hi;[lia|lia|destruct i;reflexivity|destruct i;[reflexivity|cbn[firstn nth];apply IHn;lia]].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem parameters:forall g c dep,
  length(genParams g)=genNumParams g->majorArgs(nth c(genClasses g)defaultMajor)=genParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->forall values rho,
  genNumParams g<=dep->dep<=length values->
  GeneratedMajorReading.parameterValues C M H cval env phi g c dep(HoleMonotonicity.consList(firstn dep values)rho)=
  firstn(genNumParams g)values.
Proof.
  intros g c dep hlen hargs hvars values rho hnp hdep;unfold GeneratedMajorReading.parameterValues;rewrite hargs.
  rewrite <-(FormerReplacementReading.map_seq_nth Expr(genParams g)defaultExpr)at 1;rewrite map_map,hlen.
  rewrite <-(FormerReplacementReading.map_seq_nth V(firstn(genNumParams g)values)(P.pt C M))at 1.
  rewrite length_firstn,Nat.min_l by lia;apply map_ext_in;intros i hi;apply in_seq in hi.
  assert(hn:nth_error(genParams g)i=Some(nth i(genParams g)defaultExpr))by(apply nth_error_nth';lia).
  destruct(hvars i _ hn)as[ty he];rewrite he.
  assert(hdlen:length(firstn dep values)=dep)by(rewrite length_firstn,Nat.min_l by exact hdep;reflexivity).
  pose proof(GeneratedPrefixReading.fvar_value C M H cval env phi(firstn dep values)[]rho i ty ltac:(rewrite hdlen;lia))as hr.
  cbn[length HoleMonotonicity.consList]in hr;rewrite Nat.add_0_r,hdlen in hr.
  unfold ST in hr;unfold ST;rewrite hr,!nth_firstn by lia;reflexivity.
Qed.
Theorem motive_parameters:forall g pre c s,
  prefixBinders g=Some pre->length(genParams g)=genNumParams g->motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  majorArgs(nth c(genClasses g)defaultMajor)=genParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->forall values rho,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)
    (HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho)=firstn(genNumParams g)values.
Proof.
  intros g pre c s hp hlen hs hargs hvars values rho hf;apply(parameters g c(genNumParams g+s)hlen hargs hvars);[lia|].
  destruct(MotiveSlotFacts.prefix_motive g pre c s hp hlen hs)as[ty[ht hty]].
  assert(genNumParams g+s<length pre)by(apply nth_error_Some;rewrite ht;discriminate).
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hf)as hv;
    rewrite ConstructorFieldInvariants.readFields_length in hv;lia.
Qed.
Theorem fit_firstn:forall fs gs rho values,
  HoleMonotonicity.SpineFit cval env phi rho(fs++gs)values->
  HoleMonotonicity.SpineFit cval env phi rho fs(firstn(length fs)values).
Proof.
  induction fs;intros gs rho[|x values]hf;cbn[firstn length HoleMonotonicity.SpineFit];try exact I.
  - contradiction.
  - destruct hf as[hx hxs];split;[exact hx|apply(IHfs gs(push x rho)values hxs)].
Qed.
Theorem parameters_fit:forall g pre cty pds body opened,
  prefixBinders g=Some pre->FlatPositivityMono.Scoped 0 cty->
  openPisAtFvars(genNumParams g)cty 0=Some(genParams g,opened)->
  InductiveBlocks.stripPis(genNumParams g)cty=Some(pds,body)->forall values rho,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval env phi rho pds(firstn(genNumParams g)values).
Proof.
  intros g pre cty pds body opened hp hs ho ht values rho hf.
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ ho hs pds body ht)as hdom.
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hdom by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ ht);destruct hs;lia).
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ ht)as[hlen hty].
  unfold prefixBinders in hp;destruct(optionMapM _ _)as[bs|]eqn:hbs;try discriminate;inversion hp;subst pre.
  rewrite GeneratedRecursorTypeReading.fields_append,hdom in hf;cbn[Nat.add]in hf.
  rewrite <-hlen;exact(fit_firstn pds _ rho values hf).
Qed.
End Reading.
End PrefixParameterValues.
Print Assumptions PrefixParameterValues.motive_parameters.
Print Assumptions PrefixParameterValues.parameters_fit.
