(** Actual generated IH types are independent of the number of earlier IH
    binders. Relocation acts only on the newly opened telescope variables;
    closing the telescope restores the identical source expression. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono U4Slots OpenTelescopeReading RestoredCtorReading
  GeneratedIHTypeReading CallDepthMove.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedIHDepth.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Definition typ g t tele w f d:=
  q <~ ihParts g t tele w d;;
  Some(closeTelescope(map fvarTypeD(fst q))d
    (mkAppN(motVar g t)(snd q++[mkAppN f(fst q)]))).
Lemma abstract_move:forall e cut dst d k,cut<=dst->cut<=d->
  CallDepthMove.move cut dst(abstract1 e d k)=
  abstract1(CallDepthMove.move cut dst e)(d-cut+dst)k.
Proof.
  induction e;intros cut dst d k hd he;cbn[abstract1 CallDepthMove.move];try reflexivity.
  - destruct(n<?cut)eqn:low;destruct(n=?d)eqn:same.
    + apply Nat.ltb_lt in low;apply Nat.eqb_eq in same;lia.
    + cbn[CallDepthMove.move abstract1];rewrite low.
    assert((n=?d-cut+dst)=false)by(apply Nat.eqb_neq;apply Nat.ltb_lt in low;lia).
      rewrite H;reflexivity.
    + apply Nat.eqb_eq in same;subst n;cbn[abstract1];rewrite Nat.eqb_refl;reflexivity.
    + cbn[CallDepthMove.move abstract1];rewrite low.
    assert((n-cut+dst=?d-cut+dst)=false)by(apply Nat.eqb_neq;apply Nat.ltb_ge in low;apply Nat.eqb_neq in same;lia).
      rewrite H;reflexivity.
  - rewrite IHe1,IHe2 by assumption;reflexivity.
  - rewrite IHe1,IHe2 by assumption;reflexivity.
  - rewrite IHe1,IHe2 by assumption;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - rewrite IHe by assumption;reflexivity.
Qed.
Lemma telescope_move:forall fs body d cut dst,cut<=dst->cut<=d->
  closeTelescope(map(CallDepthMove.move cut dst)fs)(d-cut+dst)(CallDepthMove.move cut dst body)=
  CallDepthMove.move cut dst(closeTelescope fs d body).
Proof.
  induction fs;intros body d cut dst hd he;[reflexivity|].
  cbn[map closeTelescope CallDepthMove.move];rewrite abstract_move by assumption.
  replace(S(d-cut+dst))with(S d-cut+dst)by lia;rewrite IHfs by lia;reflexivity.
Qed.
Lemma opener_types:forall n w d vs leaf,openPisAtFvars n w d=Some(vs,leaf)->forall cut dst,cut<=d->
  map fvarTypeD(map(CallDepthMove.move cut dst)vs)=map(CallDepthMove.move cut dst)(map fvarTypeD vs).
Proof.
  intros n w d vs leaf opened cut dst low;rewrite !map_map;apply map_ext_in;intros v inside.
  apply In_nth_error in inside as[i found].
  destruct(proj2(openPisAtFvars_vars _ _ _ _ _ opened)i v found)as[ty ->].
  cbn[CallDepthMove.move];assert((d+i<?cut)=false)by(apply Nat.ltb_ge;lia);rewrite H;reflexivity.
Qed.
Theorem parts_move:forall g t tele w d vs indices,ihParts g t tele w d=Some(vs,indices)->
  forall cut dst,cut<=d->ihParts g t tele(CallDepthMove.move cut dst w)(d-cut+dst)=
    Some(map(CallDepthMove.move cut dst)vs,map(CallDepthMove.move cut dst)indices).
Proof.
  intros g t tele w d vs indices run cut dst low;unfold ihParts in *.
  destruct(openPisAtFvars tele w d)as[[xs leaf]|]eqn:opened;try discriminate;inversion run;subst.
  rewrite(CallDepthMove.opened _ _ _ _ _ opened cut dst low);cbn[optionBind fst snd].
  rewrite CallDepthMove.args,skipn_map;reflexivity.
Qed.
Theorem scoped:forall g t tele w f d ty,Scoped d w->Scoped d f->Scoped d(motVar g t)->
  typ g t tele w f d=Some ty->Scoped d ty.
Proof.
  intros g t tele w f d ty hw hf hm run;unfold typ,ihParts in run.
  destruct(openPisAtFvars tele w d)as[[vs leaf]|]eqn:opened;try discriminate;inversion run;subst ty.
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ opened hw)as[len[fields leafScope]].
  apply RestoredCtorReading.closed_telescope_scope;[exact fields|].
  rewrite length_map,len;exact(GeneratedIHTypeReading.body_scoped _ _ _ _ _ _ _ _ opened leafScope hm hf).
Qed.
Theorem moved:forall g t tele w f d ty,typ g t tele w f d=Some ty->
  forall cut dst,cut<=dst->cut<=d->fvarRange(motVar g t)<=cut->
  typ g t tele(CallDepthMove.move cut dst w)(CallDepthMove.move cut dst f)(d-cut+dst)=
    Some(CallDepthMove.move cut dst ty).
Proof.
  intros g t tele w f d ty run cut dst forward low motive.
  unfold typ in run|-*;destruct(ihParts g t tele w d)as[[vs indices]|]eqn:parts;try discriminate.
  inversion run;subst ty;rewrite(parts_move _ _ _ _ _ _ _ parts cut dst low);cbn[optionBind fst snd];f_equal.
  unfold ihParts in parts;destruct(openPisAtFvars tele w d)as[[xs leaf]|]eqn:opened;try discriminate;inversion parts;subst.
  rewrite(opener_types _ _ _ _ _ opened cut dst low).
  rewrite <-(CallDepthMove.self(motVar g t)cut dst motive)at 1.
  rewrite <-CallDepthMove.apps.
  assert(body:CallDepthMove.move cut dst(mkAppN(motVar g t)
    (skipn(majorNumParams(nth t(genClasses g)defaultMajor))(getAppArgs leaf)++[mkAppN f vs]))=
    mkAppN(CallDepthMove.move cut dst(motVar g t))
      (map(CallDepthMove.move cut dst)(skipn(majorNumParams(nth t(genClasses g)defaultMajor))(getAppArgs leaf))++
       [CallDepthMove.move cut dst(mkAppN f vs)])).
  { rewrite CallDepthMove.apps,map_app;reflexivity. }
  rewrite <-body;apply telescope_move;assumption.
Qed.
Theorem depth:forall g t tele w f d ty,Scoped d w->Scoped d f->Scoped d(motVar g t)->
  typ g t tele w f d=Some ty->forall extra,typ g t tele w f(d+extra)=Some ty.
Proof.
  intros g t tele w f d ty hw hf hm run extra.
  pose proof(scoped _ _ _ _ _ _ _ hw hf hm run)as typeScope.
  pose proof(moved _ _ _ _ _ _ _ run d(d+extra)ltac:(lia)ltac:(lia)(proj1 hm))as result.
  rewrite Nat.sub_diag,Nat.add_0_l in result.
  rewrite(CallDepthMove.self w _ _(proj1 hw)),(CallDepthMove.self f _ _(proj1 hf)),
    (CallDepthMove.self ty _ _(proj1 typeScope))in result;exact result.
Qed.
End GeneratedIHDepth.
Print Assumptions GeneratedIHDepth.depth.
