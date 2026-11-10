(** Domain-by-domain semantics of the actual capture-avoiding table
    compiler. These equations apply to open parameter and projection
    arguments; they do not infer equality of domains from Pi equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockTail
  HoleMono SpecializedTelescopeDomains SourceTableSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableDomains.
Import UniformBlockInstall.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Fixpoint substituteFields v d fs:=match fs with
  | []=>[]|f::fs=>instantiate1Lift f v d::substituteFields v(S d)fs end.
Theorem strip_substitute:forall n e fs tail,B.stripPis n e=Some(fs,tail)->forall v d,
  B.stripPis n(instantiate1Lift e v d)=Some(substituteFields v d fs,instantiate1Lift tail v(d+n)).
Proof.
  induction n;intros e fs tail hs v d;cbn[B.stripPis]in hs.
  - inversion hs;subst;rewrite Nat.add_0_r;reflexivity.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst.
    cbn[instantiate1Lift B.stripPis substituteFields];rewrite(IHn e2 gs tail ht v(S d));cbn[option_map].
    replace(S d+n)with(d+S n)by lia;reflexivity.
Qed.
Theorem strip_closed:forall n e fs tail,B.stripPis n e=Some(fs,tail)->hasFvar e=false->Forall(fun f=>hasFvar f=false)fs.
Proof.
  induction n;intros e fs tail hs hf;cbn[B.stripPis]in hs.
  - inversion hs;constructor.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst.
    cbn[hasFvar]in hf;apply orb_false_iff in hf as[hA hB];constructor;[exact hA|exact(IHn e2 gs tail ht hB)].
Qed.
Section Domains.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint values(fs:list Expr)(rho:nat->V)(xs:list V):list V:=match fs,xs with
  | f::fs,x::xs=>interp cval env phi rho f::values fs(push x rho)xs|_,_=>[] end.
Fixpoint Denoted(fs:list Expr)(rho:nat->V)(xs:list V):Prop:=match fs,xs with
  | f::fs,x::xs=>WellDenoted cval env phi rho f /\Denoted fs(push x rho)xs|_,_=>True end.
Theorem substituted_values:forall fs,Forall(fun f=>hasFvar f=false)fs->forall v,hasFvar v=false->forall prior rho xs,
  values(substituteFields v(length prior)fs)(HM.consList prior rho)xs=
  values fs(HM.consList prior(push(interp cval env phi rho v)rho))xs.
Proof.
  intros fs hf;induction hf as[|f fs hf hfs ih];intros v hv prior rho[|x xs];try reflexivity.
  cbn[substituteFields values];rewrite(SourceTableSubstitution.reading_under cval env phi f v prior rho hf hv).
  rewrite <-(SpecializedTelescopeDomains.push_consList V prior x rho),
    <-(SpecializedTelescopeDomains.push_consList V prior x(push(interp cval env phi rho v)rho)).
  replace(S(length prior))with(length(prior++[x]))by(rewrite length_app;cbn[length];lia).
  rewrite(ih v hv(prior++[x])rho xs);reflexivity.
Qed.
Theorem substituted_denotation:forall fs,Forall(fun f=>hasFvar f=false)fs->forall v,hasFvar v=false->forall prior rho xs,
  WellDenoted cval env phi rho v->
  (Denoted(substituteFields v(length prior)fs)(HM.consList prior rho)xs<->
   Denoted fs(HM.consList prior(push(interp cval env phi rho v)rho))xs).
Proof.
  intros fs hf;induction hf as[|f fs hf hfs ih];intros v hv prior rho[|x xs]hw;try reflexivity.
  cbn[substituteFields Denoted];rewrite(SourceTableSubstitution.denotation_under cval env phi f v prior rho hf hv hw).
  rewrite <-(SpecializedTelescopeDomains.push_consList V prior x rho),
    <-(SpecializedTelescopeDomains.push_consList V prior x(push(interp cval env phi rho v)rho)).
  replace(S(length prior))with(length(prior++[x]))by(rewrite length_app;cbn[length];lia).
  rewrite(ih v hv(prior++[x])rho xs hw);reflexivity.
Qed.
Theorem compiled_values:forall n t i e bodies fs tail,
  structProjBodiesGo t n i e=Some bodies->B.stripPis n e=Some(fs,tail)->hasFvar e=false->forall rho,
  map(interp cval env phi rho)bodies=values fs rho(map(fun j=>field(S j)(rho 0))(seq i n)).
Proof.
  induction n;intros t i e bodies fs tail hr hs hf rho.
  - cbn[structProjBodiesGo]in hr;cbn[B.stripPis]in hs;inversion hr;inversion hs;reflexivity.
  - destruct e;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst fs z.
    cbn[structProjBodiesGo]in hr;destruct(structProjBodiesGo t n(S i)(instantiate1Lift e2(structProjArgP t i)0))as[rest|]eqn:hb;try discriminate.
    inversion hr;subst bodies;cbn[hasFvar]in hf;apply orb_false_iff in hf as[hA hB].
    cbn[map seq values].
    rewrite(IHn t(S i)(instantiate1Lift e2(structProjArgP t i)0)rest
      (substituteFields(structProjArgP t i)0 gs)(instantiate1Lift tail(structProjArgP t i)n)hb
      (strip_substitute n e2 gs tail ht(structProjArgP t i)0)
      (SourceTableSubstitution.substitute_free e2(structProjArgP t i)0 hB eq_refl)rho).
    pose proof(substituted_values gs(strip_closed n e2 gs tail ht hB)(structProjArgP t i)eq_refl[]rho
      (map(fun j=>field(S j)(rho 0))(seq(S i)n)))as he.
    cbn[length HM.consList structProjArgP interp]in he;rewrite he;reflexivity.
Qed.
Theorem compiled_denotation:forall n t i e bodies fs tail,
  structProjBodiesGo t n i e=Some bodies->B.stripPis n e=Some(fs,tail)->hasFvar e=false->
  (forall j,i<=j<i+n->exists entry,Env_findProj env t j=Some entry)->forall rho,
  (Forall(WellDenoted cval env phi rho)bodies<->Denoted fs rho(map(fun j=>field(S j)(rho 0))(seq i n))).
Proof.
  induction n;intros t i e bodies fs tail hr hs hf visible rho.
  - cbn[structProjBodiesGo]in hr;cbn[B.stripPis]in hs;inversion hr;inversion hs;subst.
    split;[intro;exact I|intro;constructor].
  - destruct e;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst fs z.
    cbn[structProjBodiesGo]in hr;destruct(structProjBodiesGo t n(S i)(instantiate1Lift e2(structProjArgP t i)0))as[rest|]eqn:hb;try discriminate.
    inversion hr;subst bodies;cbn[hasFvar]in hf;apply orb_false_iff in hf as[hA hB].
    rewrite Forall_cons_iff;cbn[seq map Denoted];apply and_iff_compat_l.
    rewrite(IHn t(S i)(instantiate1Lift e2(structProjArgP t i)0)rest
      (substituteFields(structProjArgP t i)0 gs)(instantiate1Lift tail(structProjArgP t i)n)hb
      (strip_substitute n e2 gs tail ht(structProjArgP t i)0)
      (SourceTableSubstitution.substitute_free e2(structProjArgP t i)0 hB eq_refl)
      ltac:(intros j hj;apply visible;lia)rho).
    assert(hv:WellDenoted cval env phi rho(structProjArgP t i)).
    { split;[apply visible;lia|exact I]. }
    pose proof(substituted_denotation gs(strip_closed n e2 gs tail ht hB)(structProjArgP t i)eq_refl[]rho
      (map(fun j=>field(S j)(rho 0))(seq(S i)n))hv)as he.
    cbn[length HM.consList structProjArgP interp]in he;exact he.
Qed.
End Domains.
End SourceTableDomains.
Print Assumptions SourceTableDomains.compiled_values.
