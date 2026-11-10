(** Generated recursor signatures and RHSs resolve in their actual final
    environment. Bare recursive placeholders and final rules share names;
    this transport does not assume their operational behavior is equal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts SourceRecursorWitness SourceGeneralPrefix BlockRecursorGeometry
  SourceResolveSyntax SourceResolveStored SourceResolutionNames SourceBasisResolution ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedResolution.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Module RS:=SourceResolveStored.
Module G:=SourceGeneralPrefix.
Lemma sum_rules:forall find np cs rhss env,Forall(SourceResolveSyntax.R env)rhss->
  Forall(fun rule=>SourceResolveSyntax.R env(rr_rhs rule))(sumRules find np cs rhss).
Proof.
  intros find np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rhss]env hr;cbn[sumRules];try solve[constructor].
  inversion hr;subst;constructor;[assumption|apply ih;assumption].
Qed.
Lemma stored_rules:forall find cv rp major rhss env,Forall(SourceResolveSyntax.R env)rhss->
  Forall(fun rule=>SourceResolveSyntax.R env(rr_rhs rule))(tgtStoredRules find cv rp major rhss).
Proof.
  intros find cv rp major rhss env hr;unfold tgtStoredRules;destruct(majorMember major);[apply sum_rules;exact hr|].
  apply Forall_map;exact(sum_rules find(majorNumParams major)(majorCtors major)rhss env hr).
Qed.
Lemma generated:forall ops envT envR g recOf cv c cs rhss,
  Forall2(BlockRecursorFacts.ConstructorRuleGenerated ops envT envR g recOf cv c)cs rhss->
  Forall(SourceResolveSyntax.R envR)rhss.
Proof.
  intros ops envT envR g recOf cv c cs rhss hr;induction hr;constructor;[|exact IHhr].
  destruct H as[_[_[_[_[hresolve rest]]]]];exact hresolve.
Qed.
Lemma infos:forall entries find p i envT envR final,
  RS.Names envT final->RS.Names envR final->
  Forall(fun entry:ConstantVal*(TargetMajor*list Expr)=>
    SourceResolveSyntax.R envT(cv_type(fst entry)) /\Forall(SourceResolveSyntax.R envR)(snd(snd entry)))entries->
  Forall(RS.Info final)(BlockRecursorGeometry.infos find p i entries).
Proof.
  induction entries as[|[cv[major rhss]]rest ih];intros find p i envT envR final nt nr checked;[constructor|].
  inversion checked as[|x xs hx hxs];subst x xs;cbn[fst snd]in hx;destruct hx as[ht hr].
  cbn[BlockRecursorGeometry.infos];constructor.
  - split;[exact(RS.expression envT final nt _ ht)|split;[intros value hv;discriminate|]].
    apply stored_rules;eapply Forall_impl;[|exact hr];intros rhs hh;exact(RS.expression envR final nr rhs hh).
  - exact(ih find p(S i)envT envR final nt nr hxs).
Qed.
Theorem installed:forall ops env p nested params table rd initial cvs block out,
  genRecCheck ops env p nested params table rd initial cvs block=ret out->RS.Stored env->
  RS.Stored(consBlockRecsT(Env_find env)p 0 out env).
Proof.
  intros ops env p nested params table rd initial cvs block out accepted old.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ accepted)as[g[pre[gens facts]]].
  destruct facts as[hp horiginal hk helim hparams hnp hslots hlevel hnormals hctors hminor hformers hprefix hpvalue ht hr].
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ ht)as[hlen[hstream[hclasses hchecked]]].
  destruct(BlockRecursorFacts.classRecsRulesOk_generated _ _ _ _ _ _ _ _ hr)as[hgenerated hnames].
  rewrite firstn_all2 in hnames by lia.
  set(final:=consBlockRecsT(Env_find env)p 0 out env).
  pose proof(proj1(BlockRecursorGeometry.generated _ _ _ _ _ _ _ _ _ _ _ accepted))as hg.
  assert(names:RS.Names env final).
  { intros n hn;exact(ResolvedReading.resolved_extend env final(G.retained _ _ hg)n hn). }
  assert(recNames:RS.Names(classFeR p(genClasses g)gens(readClasses rd)env)final).
  { apply SourceResolutionNames.recursors;[lia|exact hnames]. }
  assert(hconst:env_consts final=rev(BlockRecursorGeometry.infos(Env_find env)p 0 out)++env_consts env).
  { unfold final;rewrite BlockRecursorGeometry.installed,SourceBasisResolution.constants;reflexivity. }
  unfold RS.Stored;rewrite hconst;apply Forall_app;split.
  - apply Forall_rev;apply(infos out(Env_find env)p 0 env(classFeR p(genClasses g)gens(readClasses rd)env)final names recNames).
    apply Forall_forall;intros[cv[major rhss]]hin;split.
    + assert(hcv:In cv gens)by(rewrite <-hnames;apply in_map with(f:=@fst ConstantVal(TargetMajor*list Expr))in hin;exact hin).
      destruct(proj1(Forall_forall _ _)hchecked cv hcv)as[_[_[_[_[_[_[hresolve rest]]]]]]];exact hresolve.
    + destruct(proj1(Forall_forall _ _)hgenerated _ hin)as[c[hc hgr]].
      exact(generated _ _ _ _ _ _ _ _ _ hgr).
  - eapply Forall_impl;[|exact old];intros ci hi;exact(RS.info_names env final names ci hi).
Qed.
End SourceGeneratedResolution.
Print Assumptions SourceGeneratedResolution.installed.
