(** Exact source heads and parameters represented by member and frame
    holes. Earlier-field and call-telescope updates preserve those images. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor
  RestoredTelescopeSyntax CallSubstitutionSyntax ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module CallHoleReadback.
Import BlockInstallation BlockPositivity BlockRecursors RestoredTelescopeSyntax CallSubstitutionSyntax.
Theorem member:forall ctx prog v,ctxNumParams ctx<=v->v<hiAt ctx 0->
  nestHoleImg ctx prog v=Some(mkAppN(EConst(nth(v-ctxNumParams ctx)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx)))(ctxParams ctx)).
Proof.
  intros ctx prog;induction prog as[|h prog IH];intros v low high;cbn[nestHoleImg].
  - assert((ctxNumParams ctx<=?v)=true)by(apply Nat.leb_le;exact low).
    assert((v<?hiAt ctx 0)=true)by(apply Nat.ltb_lt;exact high);rewrite H,H0;reflexivity.
  - assert((v=?hiAt ctx(length prog))=false)by(apply Nat.eqb_neq;unfold hiAt in *;lia);rewrite H;exact(IH v low high).
Qed.
Theorem frame:forall ctx prog j h,nth_error(rev prog)j=Some h->
  nestHoleImg ctx prog(hiAt ctx 0+j)=Some(mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))
    (map(replaceFVars(nestHoleImg ctx(skipn(length prog-j)prog)))(keyArgs(holeKey h)))).
Proof.
  intros ctx prog;induction prog as[|a prog IH];intros j h selected;[destruct j;discriminate|].
  cbn[rev]in selected;destruct(Nat.lt_ge_cases j(length prog))as[small|large].
  - rewrite nth_error_app1 in selected by(rewrite length_rev;exact small).
    cbn[nestHoleImg length];assert((hiAt ctx 0+j=?hiAt ctx(length prog))=false)
      by(apply Nat.eqb_neq;unfold hiAt;lia);rewrite H,(IH j h selected).
    replace(S(length prog)-j)with(S(length prog-j))by lia;reflexivity.
  - rewrite nth_error_app2 in selected by(rewrite length_rev;exact large).
    rewrite length_rev in selected;assert(same:j=length prog).
    { destruct(j-length prog)as[|n]eqn:difference;[lia|destruct n;discriminate]. }
    subst j;rewrite Nat.sub_diag in selected;inversion selected;subst h.
    cbn[nestHoleImg length];replace(hiAt ctx 0+length prog)with(hiAt ctx(length prog))by(unfold hiAt;lia).
    rewrite Nat.eqb_refl;replace(S(length prog)-length prog)with 1 by lia;reflexivity.
Qed.
Lemma replace_apps:forall xs f image,replaceFVars image(mkAppN f xs)=mkAppN(replaceFVars image f)(map(replaceFVars image)xs).
Proof. induction xs;intros;[reflexivity|cbn[mkAppN map];apply IHxs]. Qed.
Theorem head_and_args:forall leaf image n us pre,
  replaceFVars image(getAppFn leaf)=mkAppN(EConst n us)pre->
  getAppFn(replaceFVars image leaf)=EConst n us /\
  getAppArgs(replaceFVars image leaf)=pre++map(replaceFVars image)(getAppArgs leaf).
Proof.
  intros leaf image n us pre head;rewrite <-(mkAppN_getApp leaf) at 1 2;rewrite !replace_apps,head.
  rewrite !ReplacementSpines.getAppFn_apps,!ReplacementSpines.getAppArgs_apps;split;reflexivity.
Qed.
Theorem staged_hole:forall ctx prog fvs i tel v,v<hiAt ctx(length prog)->
  imagesAfter(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)tel v=nestHoleImg ctx prog v.
Proof. intros;rewrite !imagesAfter_below by lia;reflexivity. Qed.
End CallHoleReadback.
Print Assumptions CallHoleReadback.frame.
