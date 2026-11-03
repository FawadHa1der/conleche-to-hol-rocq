(** Whole-application and free-variable replacement preserve individual
    telescope domains, including their interpretation under earlier field
    values. This avoids inferring domains from collapsed Pi type equality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono CtorReturn ReplacementReading FreeReplacementReading CrestReading
  CrestReturnFacts FormerReplacementReading ParameterReading DeclaredCrestReading SpecializedTelescopeDomains SpecializedTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module ReplacementDomainReading.
Import BlockInstallation BlockPositivity OpenTyping WholeApplicationReading FreeVariableReplacementReading
  SpecializedTelescopeDomains SpecializedTelescopeReading.
Lemma raw_apps:forall fs d k,RawScoped d k fs->forall f b n,
  (forall c us h,f c us=Some h->bvarBound h=0 /\ fvarRange h<=d)->RawScoped d k(map(replaceApps f b n)fs).
Proof.
  induction fs;intros d k hs f b n hf;[exact I|destruct hs as[[ha hb]hfs];split;[split|]].
  - apply ConstructorCrestReading.replaceApps_fvarRange;[intros;exact(proj2(hf _ _ _ H))|exact ha].
  - pose proof(ConstructorCrestReading.replaceApps_bvarBound f b n(fun c us h hh=>proj1(hf c us h hh))a);lia.
  - apply IHfs;assumption.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma shift_consList:forall(prior:list V)(rho:nat->V),ShiftFrame(length prior)(HoleMonotonicity.consList prior rho)rho.
Proof. intros prior rho i;rewrite ConstructorReturnReading.consList_high by lia;f_equal;lia. Qed.
Theorem apps_domains:forall fs d k f b n base,
  (forall c us h,f c us=Some h->bvarBound h=0)->ImageLaw cval env phi f b n d base->
  forall prior,length prior=k->Reads cval env phi(HoleMonotonicity.consList prior base)(HoleMonotonicity.consList prior base)
    (closeFields d k fs)(closeFields d k(map(replaceApps f b n)fs)).
Proof.
  induction fs;intros d k f b n base hc hl prior hp;[exact I|split].
  - apply(replaceApps_read cval env phi f b n d base hc hl a k);rewrite <-hp;apply shift_consList.
  - intro x;rewrite <-(push_consList V prior x base);apply IHfs;[exact hc|exact hl|rewrite length_app;cbn[length];lia].
Qed.
Theorem free_domains:forall fs ds k,RawScoped ds k fs->forall f dt source target,
  (forall i h,f i=Some h->bvarBound h=0)->FreeImageLaw cval env phi f ds dt source target->
  forall prior,length prior=k->Reads cval env phi(HoleMonotonicity.consList prior source)(HoleMonotonicity.consList prior target)
    (closeFields ds k fs)(closeFields dt k(map(replaceFVars f)fs)).
Proof.
  induction fs;intros ds k hs f dt source target hc hl prior hp;[exact I|destruct hs as[[ha hb]hfs];split].
  - apply(replaceFVars_read cval env phi f ds dt source target hc hl a k _ _ ha hb).
    + rewrite <-hp;apply shift_consList.
    + rewrite <-hp;apply shift_consList.
    + intros i hi;apply ConstructorReturnReading.consList_low;lia.
  - intro x;rewrite <-(push_consList V prior x source),<-(push_consList V prior x target).
    apply IHfs;[exact hfs|exact hc|exact hl|rewrite length_app;cbn[length];lia].
Qed.
End Reading.
End ReplacementDomainReading.
Print Assumptions ReplacementDomainReading.apps_domains.
Print Assumptions ReplacementDomainReading.free_domains.
