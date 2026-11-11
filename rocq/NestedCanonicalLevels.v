(** The installed no-member-occurrence guard makes canonical nested
    abstraction commute with changing the block's universe arguments.
    Syntactic level equality is retained exactly as in the source. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity NestedSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCanonicalLevels.
Import BlockInstallation BlockPositivity.
Lemma levels_refl:forall us,InductiveBlocks.levelListEq us us=true.
Proof. induction us;cbn[InductiveBlocks.levelListEq];[reflexivity|rewrite Level_eqb_refl,IHus;reflexivity]. Qed.
Lemma levels_sound:forall us vs,InductiveBlocks.levelListEq us vs=true->us=vs.
Proof.
  induction us;intros[|v vs]equal;cbn[InductiveBlocks.levelListEq]in equal;try discriminate;[reflexivity|].
  apply andb_true_iff in equal as[head tail];apply Level_eqb_eq in head;subst;f_equal;apply IHus;exact tail.
Qed.
Lemma name_member:forall names c,In c names->Name_mem c names=true.
Proof.
  induction names as[|a names IH];intros c member;[contradiction|].
  destruct member as[<-|member];cbn[Name_mem];[rewrite Name_eqb_refl;reflexivity|rewrite IH by exact member;apply orb_true_r].
Qed.
Section Levels.
Variables(names lps:list Name)(us:list Level)(n:nat).
Hypothesis substituted:map(UniverseCompare.subst lps us)(map LParam lps)=us.
Local Abbreviation old:=(nestCanonSub names(map LParam lps)n).
Local Abbreviation new:=(nestCanonSub names us n).
Lemma node:forall e,nestOcc names 0 0(replaceApps old 0 n e)=false->
  appHole new 0 n(instantiateLevels lps us e)=appHole old 0 n e /\
  forall h,appHole old 0 n e=Some h->instantiateLevels lps us h=h.
Proof.
  intros e free;unfold appHole;rewrite NestedSubstitutionSyntax.levels_ph.
  destruct(phApp 0 e n)as[[c vs]|]eqn:spine.
  - cbn[option_map optionBind fst snd];unfold nestCanonSub.
    destruct(InductiveBlocks.findNameIdx names c)as[m|]eqn:member.
    + destruct(InductiveBlocks.levelListEq vs(map LParam lps))eqn:levels.
      * apply levels_sound in levels;subst vs;rewrite substituted,levels_refl.
        split;[reflexivity|intros h equal;inversion equal;reflexivity].
      * assert(missing:appHole old 0 n e=None).
        { unfold appHole,old,nestCanonSub;rewrite spine;cbn[optionBind fst snd];rewrite levels;reflexivity. }
        pose proof(InductiveBlocks.findNameIdx_sound names c m member)as selected.
        pose proof(NestedSubstitutionSyntax.unreplaced_head old 0 n names 0 0 c vs
          (name_member names c(nth_error_In names m selected))n e spine ltac:(lia)(or_intror missing))as remains.
        rewrite free in remains;discriminate.
    + assert(missing:appHole old 0 n e=None).
      { unfold appHole,old,nestCanonSub;rewrite spine;cbn[optionBind fst snd];rewrite member;destruct(InductiveBlocks.levelListEq vs(map LParam lps));reflexivity. }
      destruct(InductiveBlocks.levelListEq(map(UniverseCompare.subst lps us)vs)us),
        (InductiveBlocks.levelListEq vs(map LParam lps));cbn[option_map];split;try reflexivity;discriminate.
  - cbn[option_map optionBind];split;[reflexivity|discriminate].
Qed.
Theorem replacement:forall e,nestOcc names 0 0(replaceApps old 0 n e)=false->
  replaceApps new 0 n(instantiateLevels lps us e)=instantiateLevels lps us(replaceApps old 0 n e).
Proof.
  induction e;intro free;try reflexivity.
  - destruct(node(EConst n0 l)free)as[hit fixed].
    change(match appHole new 0 n(instantiateLevels lps us(EConst n0 l))with Some h=>h|None=>instantiateLevels lps us(EConst n0 l)end=
      instantiateLevels lps us(match appHole old 0 n(EConst n0 l)with Some h=>h|None=>EConst n0 l end)).
    rewrite hit;destruct(appHole old 0 n(EConst n0 l))as[h|]eqn:found;[symmetry;apply fixed;reflexivity|reflexivity].
  - destruct(node(EApp e1 e2)free)as[hit fixed].
    change(match appHole new 0 n(instantiateLevels lps us(EApp e1 e2))with Some h=>h|None=>EApp(replaceApps new 0 n(instantiateLevels lps us e1))(replaceApps new 0 n(instantiateLevels lps us e2))end=
      instantiateLevels lps us(match appHole old 0 n(EApp e1 e2)with Some h=>h|None=>EApp(replaceApps old 0 n e1)(replaceApps old 0 n e2)end)).
    rewrite hit;destruct(appHole old 0 n(EApp e1 e2))as[h|]eqn:found.
    + symmetry;apply fixed;reflexivity.
    + cbn[replaceApps]in free;rewrite found in free;apply orb_false_iff in free as[left right].
      cbn[instantiateLevels];rewrite IHe1,IHe2 by assumption;reflexivity.
  - cbn[replaceApps nestOcc]in free;apply orb_false_iff in free as[left right].
    cbn[instantiateLevels replaceApps];rewrite IHe1,IHe2 by assumption;reflexivity.
  - cbn[replaceApps nestOcc]in free;apply orb_false_iff in free as[left right].
    cbn[instantiateLevels replaceApps];rewrite IHe1,IHe2 by assumption;reflexivity.
  - cbn[replaceApps nestOcc]in free;apply orb_false_iff in free as[pair right];apply orb_false_iff in pair as[left middle].
    cbn[instantiateLevels replaceApps];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - cbn[replaceApps nestOcc]in free;cbn[instantiateLevels replaceApps];rewrite IHe by exact free;reflexivity.
Qed.
Theorem crest:forall e a,nestCanonCrest names(map LParam lps)n e=Some a->
  nestOcc names 0 0 a=false->
  nestCanonCrest names us n(instantiateLevels lps us e)=Some(instantiateLevels lps us a).
Proof.
  intros e a run free;unfold nestCanonCrest in run|-*.
  destruct(instPisWith(nestPhs n)e)as[tail|]eqn:opened;try discriminate.
  inversion run;subst a;rewrite(NestedSubstitutionSyntax.levels_canonical_open n e tail opened lps us).
  cbn[option_map];rewrite replacement by exact free;reflexivity.
Qed.
End Levels.
End NestedCanonicalLevels.
Print Assumptions NestedCanonicalLevels.crest.
