(** The exact raw nonrecursion test prevents canonical member-hole
    replacement in every constructor field domain. After parameter
    substitution, the retained domains mention only the supplied parameter
    variables. This is a syntactic fact, independent of source soundness. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts
  MajorPreparation SourceFrame ReplacementReading CrestReading CrestReturnFacts HoleGapPreservation.
Import ListNotations.
Unset Implicit Arguments.
Module NonrecursiveCrest.
Import BlockInstallation BlockPositivity OpenSyntaxFacts MajorPreparation SourceFrame HoleGapPreservation.
Module B:=InductiveBlocks.
Lemma find_absent:forall names c,Name_mem c names=false->B.findNameIdx names c=None.
Proof.
  induction names as[|a names ih];intros c hn;[reflexivity|].
  cbn[Name_mem B.findNameIdx]in *;apply orb_false_iff in hn as[ha hn].
  destruct(Name_eqb a c)eqn:he;[apply Name_eqb_eq in he;subst c;rewrite Name_eqb_refl in ha;discriminate|rewrite(ih c hn);reflexivity].
Qed.
Lemma phApp_head:forall n e b c us,phApp b e n=Some(c,us)->getAppFn e=EConst c us.
Proof.
  induction n;intros e b c us hr;destruct e;cbn[phApp]in hr;try discriminate.
  - inversion hr;reflexivity.
  - destruct e2;discriminate.
  - destruct e2;try discriminate;destruct(n0 =? b+n);try discriminate;apply IHn in hr;exact hr.
Qed.
Lemma head_mentions:forall e names,B.mentionsAnyConst names e=false->B.mentionsAnyConst names(getAppFn e)=false.
Proof. induction e;intros names hn;try exact hn;apply orb_false_iff in hn as[ha hb];exact(IHe1 names ha). Qed.
Lemma canon_miss:forall names us np e,B.mentionsAnyConst names e=false->
  appHole(nestCanonSub names us np)0 np e=None.
Proof.
  intros names us np e hn;unfold appHole;destruct(phApp 0 e np)as[[c vs]|]eqn:hp;[|reflexivity].
  pose proof(head_mentions e names hn)as hh;rewrite(phApp_head np e 0 c vs hp)in hh.
  cbn[B.mentionsAnyConst]in hh;cbn[optionBind fst snd];unfold nestCanonSub.
  rewrite(find_absent names c hh);destruct(B.levelListEq vs us);reflexivity.
Qed.
Theorem replace_identity:forall e names us np,B.mentionsAnyConst names e=false->
  replaceApps(nestCanonSub names us np)0 np e=e.
Proof.
  induction e;intros names us np hn;cbn[replaceApps];try reflexivity.
  - rewrite(canon_miss names us np(EConst n l)hn);reflexivity.
  - rewrite(canon_miss names us np(EApp e1 e2)hn);apply orb_false_iff in hn as[ha hb].
    rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb);reflexivity.
  - apply orb_false_iff in hn as[ha hb];rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb);reflexivity.
  - apply orb_false_iff in hn as[ha hb];rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb);reflexivity.
  - apply orb_false_iff in hn as[hab hc];apply orb_false_iff in hab as[ha hb].
    rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb),(IHe3 _ _ _ hc);reflexivity.
  - apply orb_false_iff in hn as[hs he];rewrite(IHe _ _ _ he);reflexivity.
Qed.
Lemma mentions_instantiate:forall e names v k,B.mentionsAnyConst names e=false->B.mentionsAnyConst names v=false->
  B.mentionsAnyConst names(instantiate1 e v k)=false.
Proof.
  induction e;intros names v k he hv;cbn[instantiate1 B.mentionsAnyConst]in *;try reflexivity;try exact he.
  - destruct(n =? k);[exact hv|destruct(k <? n);reflexivity].
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply orb_false_iff in he as[hs hx];rewrite hs,IHe by assumption;reflexivity.
Qed.
Lemma domains_instantiate:forall e names j ty k,B.piDomsMentionAny names e=false->B.mentionsAnyConst names ty=false->
  B.piDomsMentionAny names(instantiate1 e(EFVar j ty)k)=false.
Proof.
  induction e;intros names j ty k he ht;cbn[instantiate1 B.piDomsMentionAny]in *;try reflexivity.
  - destruct(n =? k);[reflexivity|destruct(k <? n);reflexivity].
  - apply orb_false_iff in he as[ha hb];rewrite(mentions_instantiate e1 names(EFVar j ty)k ha ht),(IHe2 _ _ _ _ hb ht);reflexivity.
Qed.
Lemma instantiate_domains:forall args names e tail,
  (forall a,In a args->exists i,a=EFVar i(ESort LZero))->
  instPisWith args e=Some tail->B.piDomsMentionAny names e=false->B.piDomsMentionAny names tail=false.
Proof.
  induction args as[|a args ih];intros names e tail hp hr hn;[inversion hr;subst;exact hn|].
  destruct(hp a(or_introl eq_refl))as[i ->];destruct e;try discriminate.
  cbn[instPisWith]in hr;apply orb_false_iff in hn as[ha hb];eapply ih;[|exact hr|].
  - intros a hi;apply hp;right;exact hi.
  - apply domains_instantiate;[exact hb|reflexivity].
Qed.
Lemma strip_domains:forall n e fs body (names:list Name),
  B.stripPis n e=Some(fs,body)->B.piDomsMentionAny names e=false->
  Forall(fun a=>B.mentionsAnyConst names a=false)fs.
Proof.
  induction n;intros e fs body names hr hn;[inversion hr;constructor|].
  destruct e;try discriminate;cbn[B.stripPis]in hr;destruct(B.stripPis n e2)as[[xs z]|]eqn:hz;try discriminate.
  inversion hr;subst;apply orb_false_iff in hn as[ha hb];constructor;[exact ha|eapply IHn;eassumption].
Qed.
Lemma strip_ranges:forall n e fs body bound,B.stripPis n e=Some(fs,body)->fvarRange e<=bound->
  Forall(fun a=>fvarRange a<=bound)fs.
Proof.
  induction n;intros e fs body bound hr hb;[inversion hr;constructor|].
  destruct e;try discriminate;cbn[B.stripPis]in hr;destruct(B.stripPis n e2)as[[xs z]|]eqn:hz;try discriminate.
  inversion hr;subst;cbn[fvarRange]in hb;constructor;[lia|eapply IHn;[exact hz|lia]].
Qed.
Lemma replace_gap:forall e ds holes p,(forall x,In x ds->Gap p x)->fvarRange e<=length ds->
  Gap p(replaceFVars(nestKeyMap ds holes)e).
Proof.
  induction e;intros ds holes p hd he;cbn[replaceFVars];try(intros i ty hi;contradiction).
  - cbn[fvarRange]in he;unfold nestKeyMap;assert(hi:(n <? length ds)=true)by(apply Nat.ltb_lt;lia);rewrite hi.
    destruct(nth_error ds n)as[x|]eqn:hx;[apply hd;eapply nth_error_In;exact hx|apply nth_error_None in hx;lia].
  - intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(IHe1 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)|exact(IHe2 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)].
  - intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(IHe1 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)|exact(IHe2 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)].
  - intros i ty hi;apply in_app_iff in hi as[hi|hi];[exact(IHe1 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)|exact(IHe2 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)].
  - intros i ty hi;cbn[fvarLeaves]in hi;repeat rewrite in_app_iff in hi;destruct hi as[hi|[hi|hi]];
      [exact(IHe1 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)|exact(IHe2 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)|exact(IHe3 ds holes p hd ltac:(cbn[fvarRange]in he;lia) i ty hi)].
  - apply IHe;assumption.
Qed.
Theorem fields:forall names us ds holes cty crest tail n fs body p,
  B.piDomsMentionAny names cty=false->fvarRange cty<=length ds->bvarBound cty=0->
  (forall x,In x ds->Gap p x)->nestCrest names us ds holes cty=Some crest->
  instPisWith(nestPhs(length ds))cty=Some tail->B.stripPis n tail=Some(fs,body)->
  exists rest,B.stripPis n crest=Some(map(replaceFVars(nestKeyMap ds holes))fs,rest) /\
    Forall(Gap p)(map(replaceFVars(nestKeyMap ds holes))fs).
Proof.
  intros names us ds holes cty crest tail n fs body p hn hf hb hd hr ht hs.
  assert(htn:B.piDomsMentionAny names tail=false).
  { eapply instantiate_domains;[|exact ht|exact hn];intros a ha;unfold nestPhs in ha;apply in_map_iff in ha as[i[<- hi]];exists i;reflexivity. }
  pose proof(strip_domains n tail fs body names hs htn)as hfs.
  pose proof(proj1(ConstructorCrestReading.instPisWith_scoped _ _ _ _
    (ConstructorCrestReading.nestPhs_scoped(length ds)(length ds)ltac:(lia))hf hb ht))as htf.
  pose proof(strip_ranges n tail fs body(length ds)hs htf)as hfr.
  unfold nestCrest,nestCanonCrest in hr;rewrite ht in hr;inversion hr;subst crest.
  pose proof(CrestReturnFacts.stripPis_replaceApps n tail fs body hs(nestCanonSub names us(length ds))0(length ds))as hsa.
  assert(hmap:map(replaceApps(nestCanonSub names us(length ds))0(length ds))fs=fs).
  { transitivity(map(fun a=>a)fs);[apply map_ext_in;intros a ha;apply replace_identity;rewrite Forall_forall in hfs;exact(hfs a ha)|apply map_id]. }
  rewrite hmap in hsa;exists(replaceFVars(nestKeyMap ds holes)(replaceApps(nestCanonSub names us(length ds))0(length ds)body));split.
  - apply CrestReturnFacts.stripPis_replaceFVars;exact hsa.
  - apply Forall_map,Forall_forall;intros a ha;apply replace_gap;[exact hd|rewrite Forall_forall in hfr;exact(hfr a ha)].
Qed.
Theorem raw_block:forall p member ctor nf,B.blockRawRec p=false->In member(B.bs_members p)->In(ctor,nf)(B.ms_ctors member)->
  B.piDomsMentionAny(B.memberNames p)(cv_type ctor)=false.
Proof.
  intros p member ctor nf hr hm hc;unfold B.blockRawRec in hr.
  destruct(B.piDomsMentionAny(B.memberNames p)(cv_type ctor))eqn:he;[|reflexivity].
  assert(existsb(fun ms=>existsb(fun c=>B.piDomsMentionAny(B.memberNames p)(cv_type(fst c)))(B.ms_ctors ms))(B.bs_members p)=true).
  { apply existsb_exists;exists member;split;[exact hm|apply existsb_exists;exists(ctor,nf);auto]. }
  congruence.
Qed.
End NonrecursiveCrest.
Print Assumptions NonrecursiveCrest.fields.
