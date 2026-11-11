(** Exact name-directed permutation from a reached nested group to a
    stored block's canonical holes. The source group need not have the
    same order as the stored mutual block. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity
  NestedReplacementCongruence.
Import ListNotations.
Unset Implicit Arguments.
Module NestedGroupSubstitution.
Import BlockInstallation BlockPositivity.
Definition holeImage(gnames:list Name)(holes:list Expr)c:=
  match InductiveBlocks.findNameIdx gnames c with
  |Some j=>nth j holes(ESort LZero)|None=>ESort LZero end.
Definition reorder names gnames holes:=map(holeImage gnames holes)names.
Lemma find_exists:forall names c,In c names->exists i,InductiveBlocks.findNameIdx names c=Some i.
Proof.
  induction names as[|a names IH];intros c member;[contradiction|].
  cbn[InductiveBlocks.findNameIdx];destruct(Name_eqb a c)eqn:equal;[exists 0;reflexivity|].
  destruct member as[<-|member];[rewrite Name_eqb_refl in equal;discriminate|].
  destruct(IH c member)as[i found];rewrite found;exists(S i);reflexivity.
Qed.
Lemma find_in:forall names c i,InductiveBlocks.findNameIdx names c=Some i->In c names.
Proof. intros;eapply nth_error_In;apply InductiveBlocks.findNameIdx_sound;exact H. Qed.
Lemma hit_agreement:forall names gnames,
  (forall c,In c gnames<->In c names)->forall c,
  isSome(InductiveBlocks.findNameIdx gnames c)=isSome(InductiveBlocks.findNameIdx names c).
Proof.
  intros names gnames members c;destruct(InductiveBlocks.findNameIdx gnames c)as[j|]eqn:group,
    (InductiveBlocks.findNameIdx names c)as[m|]eqn:stored;try reflexivity.
  - destruct(find_exists names c(proj1(members c)(find_in gnames c j group)))as[i other];rewrite stored in other;discriminate.
  - destruct(find_exists gnames c(proj2(members c)(find_in names c m stored)))as[i other];rewrite group in other;discriminate.
Qed.
Lemma selected:forall names gnames holes c m j,
  InductiveBlocks.findNameIdx names c=Some m->InductiveBlocks.findNameIdx gnames c=Some j->
  nth_error(reorder names gnames holes)m=Some(nth j holes(ESort LZero)).
Proof.
  intros names gnames holes c m j member group;unfold reorder;rewrite nth_error_map,
    (InductiveBlocks.findNameIdx_sound names c m member);cbn[option_map];unfold holeImage;rewrite group;reflexivity.
Qed.
Theorem replacement:forall names gnames us ds holes,
  (forall c,In c gnames<->In c names)->length gnames<=length holes->forall e,
  fvarRange e<=length ds->
  replaceFVars(nestKeyMap ds holes)(replaceApps(nestCanonSub gnames us(length ds))0(length ds)e)=
  replaceFVars(nestKeyMap ds(reorder names gnames holes))(replaceApps(nestCanonSub names us(length ds))0(length ds)e).
Proof.
  intros names gnames us ds holes members count e bound.
  apply(NestedReplacementCongruence.replaced _ _ _ _ 0(length ds)(length ds));[| | |exact bound].
  - intros c vs;unfold nestCanonSub;destruct(InductiveBlocks.levelListEq vs us);[|reflexivity].
    pose proof(hit_agreement names gnames members c)as same.
    destruct(InductiveBlocks.findNameIdx gnames c),(InductiveBlocks.findNameIdx names c);cbn[option_map isSome]in *;exact same.
  - intros c vs x y hx hy;unfold nestCanonSub in hx,hy.
    destruct(InductiveBlocks.levelListEq vs us);try discriminate.
    destruct(InductiveBlocks.findNameIdx gnames c)as[j|]eqn:group;try discriminate.
    destruct(InductiveBlocks.findNameIdx names c)as[m|]eqn:stored;try discriminate.
    inversion hx;inversion hy;subst x y;cbn[replaceFVars];unfold nestKeyMap.
    assert(jbound:j<length holes).
    { pose proof(InductiveBlocks.findNameIdx_sound gnames c j group)as found.
      assert(j<length gnames)by(apply nth_error_Some;rewrite found;discriminate);lia. }
    assert(left:(length ds+j <? length ds)=false)by(apply Nat.ltb_ge;lia).
    assert(right:(length ds+m <? length ds)=false)by(apply Nat.ltb_ge;lia).
    rewrite left,right;replace(length ds+j-length ds)with j by lia;replace(length ds+m-length ds)with m by lia.
    rewrite(selected names gnames holes c m j stored group),(@nth_error_nth' Expr holes j(ESort LZero)jbound);reflexivity.
  - intros i bound';unfold nestKeyMap;assert(test:(i <? length ds)=true)by(apply Nat.ltb_lt;exact bound');rewrite test;reflexivity.
Qed.
End NestedGroupSubstitution.
Print Assumptions NestedGroupSubstitution.replacement.
