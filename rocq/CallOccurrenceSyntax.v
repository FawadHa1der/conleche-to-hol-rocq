(** K53's actual member-occurrence guard excludes a hole-free walk leaf.
    Read-back can introduce a member only at a genuine hole coordinate;
    prior fields are renamed to free variables and add no occurrence. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  RestoredTelescopeSyntax ClassFieldFacts CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallOccurrenceSyntax.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck RestoredTelescopeSyntax CallSubstitutionSyntax.
Lemma apps:forall xs f names lo hi,nestOcc names lo hi(mkAppN f xs)=
  nestOcc names lo hi f||existsb(nestOcc names lo hi)xs.
Proof.
  induction xs;intros;[cbn[mkAppN existsb];symmetry;apply orb_false_r|].
  cbn[mkAppN existsb];rewrite IHxs;cbn[nestOcc];symmetry;apply orb_assoc.
Qed.
Lemma pis:forall ds e names lo hi,nestOcc names lo hi(InductiveBlocks.mkPis ds e)=
  existsb(nestOcc names lo hi)ds||nestOcc names lo hi e.
Proof. induction ds;intros;cbn[InductiveBlocks.mkPis existsb nestOcc];[reflexivity|rewrite IHds;apply orb_assoc]. Qed.
Lemma abstract:forall e names lo hi dep k,hi<=dep->
  nestOcc names lo hi(abstract1 e dep k)=nestOcc names lo hi e.
Proof.
  induction e;intros names lo hi dep k high;cbn[abstract1 nestOcc];try reflexivity.
  - destruct(n=?dep)eqn:same;[apply Nat.eqb_eq in same;subst;cbn[nestOcc]|reflexivity].
    assert((dep<?hi)=false)by(apply Nat.ltb_ge;exact high);rewrite H;symmetry;apply andb_false_r.
  - rewrite IHe1,IHe2 by exact high;reflexivity.
  - rewrite IHe1,IHe2 by exact high;reflexivity.
  - rewrite IHe1,IHe2 by exact high;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by exact high;reflexivity.
  - apply IHe;exact high.
Qed.
Definition Safe names lo hi f:=forall v y,f v=Some y->(lo<=v /\v<hi)\/nestOcc names 0 0 y=false.
Theorem replace_free:forall names lo hi f,Safe names lo hi f->forall e,
  nestOcc names lo hi e=false->nestOcc names 0 0(replaceFVars f e)=false.
Proof.
  intros names lo hi f safe e;induction e;intro free;cbn[replaceFVars nestOcc]in *;try exact free;try reflexivity.
  - destruct(f n)as[y|]eqn:found;[|reflexivity].
    destruct(safe n y found)as[[low high]|safeY];[|exact safeY].
    assert((lo<=?n)=true)by(apply Nat.leb_le;exact low).
    assert((n<?hi)=true)by(apply Nat.ltb_lt;exact high);rewrite H,H0 in free;discriminate.
  - apply orb_false_iff in free as[a b];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in free as[a b];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in free as[a b];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in free as[ab c];apply orb_false_iff in ab as[a b];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;exact free.
Qed.
Lemma hole_above:forall ctx prog v,hiAt ctx(length prog)<=v->nestHoleImg ctx prog v=None.
Proof.
  intros ctx prog;induction prog as[|h prog IH];intros v high;cbn[nestHoleImg].
  - assert((v<?hiAt ctx 0)=false)by(apply Nat.ltb_ge;exact high);rewrite H,andb_false_r;reflexivity.
  - assert((v=?hiAt ctx(length prog))=false)by(apply Nat.eqb_neq;unfold hiAt in *;cbn[length]in high;lia).
    rewrite H;apply IH;unfold hiAt in *;cbn[length]in high;lia.
Qed.
Lemma holes_safe:forall ctx prog,Safe(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))(nestHoleImg ctx prog).
Proof.
  intros ctx prog v y found;left;split.
  - destruct(Nat.lt_ge_cases v(ctxNumParams ctx))as[low|high];[rewrite hole_below_parameters in found by exact low;discriminate|exact high].
  - destruct(Nat.lt_ge_cases v(hiAt ctx(length prog)))as[low|high];[exact low|rewrite hole_above in found by exact high;discriminate].
Qed.
Lemma updated_safe:forall names lo hi f d x,Safe names lo hi f->hi<=d->nestOcc names 0 0 x=false->Safe names lo hi(update f d x).
Proof. intros names lo hi f d x safe high free v y found;unfold update in found;destruct(v=?d);[inversion found;subst y;right;exact free|exact(safe v y found)]. Qed.
Theorem fields_safe:forall names lo hi xs f d,Safe names lo hi f->hi<=d->
  Forall(fun x=>nestOcc names 0 0 x=false)xs->Safe names lo hi(imagesAfter f d xs).
Proof.
  intros names lo hi xs;induction xs as[|x xs IH];intros f d safe high free;[exact safe|].
  inversion free;subst;cbn[imagesAfter];apply IH;[apply updated_safe;assumption|lia|assumption].
Qed.
Lemma firstn_occ:forall names lo hi xs n,existsb(nestOcc names lo hi)(firstn n xs)=true->existsb(nestOcc names lo hi)xs=true.
Proof.
  intros names lo hi xs n occurs;apply existsb_exists in occurs as[e[inside occurs]];apply existsb_exists;exists e;split;[|exact occurs].
  rewrite <-(firstn_skipn n xs);apply in_or_app;left;exact inside.
Qed.
Theorem k53_mentions:forall ops env p tys mc tele major f,
  targetK53 ops env p tys mc tele major f=ret true->nestOcc(InductiveBlocks.memberNames p)0 0 f=true.
Proof.
  intros ops env p tys mc tele major f accepted.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)as[ds[leaf[n[us[vs[strip[head[majorHead[domains[args[indices[occ matched]]]]]]]]]]]].
  rewrite apps in occ;apply orb_true_iff in occ as[headOcc|argOcc].
  all:rewrite <-(proj2(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)),pis;apply orb_true_iff;right;
    rewrite <-(mkAppN_getApp leaf),head,apps;apply orb_true_iff.
  - left;exact headOcc.
  - right;exact(firstn_occ _ _ _ _ _ argOcc).
Qed.
End CallOccurrenceSyntax.
Print Assumptions CallOccurrenceSyntax.k53_mentions.
