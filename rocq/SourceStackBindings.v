(** Concrete annotated source variables for a positivity stack. The
    context extends the root variables in reverse stack order; an actual
    group frame appends precisely the checker's generated group holes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedIndexSyntax
  NestedGroupValuation SourceFrame SourceVariableBindings SourceOpenBindings NestedSourceBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStackBindings.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition holeType ctx h:=match ctxFind ctx(keyName(holeKey h))with
  |Some(CIInd cv _)=>match instPisWith(keyArgs(holeKey h))(instantiateLevels(cv_lparams cv)(keyLevels(holeKey h))(cv_type cv))with
    |Some ty=>ty|None=>ESort LZero end
  |_=>ESort LZero end.
Fixpoint extend ctx hi hs:=match hs with
  |[]=>[]|h::hs=>EFVar hi(holeType ctx h)::extend ctx(S hi)hs end.
Definition vars ctx root prog:=root++extend ctx(length root)(rev prog).
Lemma extend_length:forall ctx hs hi,length(extend ctx hi hs)=length hs.
Proof. intros ctx hs;induction hs;intro hi;cbn;auto. Qed.
Lemma length_vars:forall ctx root prog,length(vars ctx root prog)=length root+length prog.
Proof. intros;unfold vars;rewrite length_app,extend_length,length_rev;reflexivity. Qed.
Lemma empty:forall ctx root,vars ctx root[]=root.
Proof. intros;unfold vars;cbn;apply app_nil_r. Qed.
Lemma extend_append:forall ctx hs more hi,
  extend ctx hi(hs++more)=extend ctx hi hs++extend ctx(hi+length hs)more.
Proof.
  intros ctx hs;induction hs;intros more hi;cbn.
  - rewrite Nat.add_0_r;reflexivity.
  - rewrite IHhs;replace(S hi+length hs)with(hi+S(length hs))by lia;reflexivity.
Qed.
Lemma extend_at:forall ctx hs i h hi,nth_error hs i=Some h->
  nth_error(extend ctx hi hs)i=Some(EFVar(hi+i)(holeType ctx h)).
Proof.
  intros ctx hs;induction hs as[|a hs ih];intros[|i]h hi found;cbn in found;try discriminate.
  - inversion found;subst;cbn;rewrite Nat.add_0_r;reflexivity.
  - cbn[extend nth_error];rewrite(ih i h(S hi)found);replace(S hi+i)with(hi+S i)by lia;reflexivity.
Qed.
Lemma group_type:forall ctx hi us ds grp,
  (forall p,In p grp->exists ni,nestInstType ctx hi(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  forall p,In p grp->holeType ctx(mkNestHole(mkNestKey(fst p)us ds)hi)=snd p.
Proof.
  intros ctx hi us ds grp instances p member;destruct(instances p member)as[ni run].
  destruct(NestedIndexSyntax.checked ctx hi _ ni(snd p)run)as[cv[caps[s[found[arity[strip[inst rest]]]]]]].
  unfold holeType;cbn[holeKey keyName keyArgs keyLevels]in *;rewrite found,inst;reflexivity.
Qed.
Theorem group_extend:forall ctx origin us ds grp,
  (forall p,In p grp->exists ni,nestInstType ctx origin(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  forall hi,extend ctx hi(grpNews us ds origin grp)=grpHoles hi grp.
Proof.
  intros ctx origin us ds grp instances hi;apply nth_error_ext;intro i.
  destruct(nth_error grp i)as[p|]eqn:found.
  - rewrite(NestedGroupValuation.hole_at hi grp i p found).
    rewrite(extend_at ctx(grpNews us ds origin grp)i(mkNestHole(mkNestKey(fst p)us ds)origin)hi
      ltac:(unfold grpNews;rewrite nth_error_map,found;reflexivity)).
    rewrite(group_type ctx origin us ds grp instances p(nth_error_In _ _ found));reflexivity.
  - apply nth_error_None in found.
    assert(absent:nth_error(grpHoles hi grp)i=None)by(apply nth_error_None;rewrite NestedSourceBindings.holes_length;exact found).
    rewrite absent;apply nth_error_None;rewrite extend_length;unfold grpNews;rewrite length_map;exact found.
Qed.
Theorem frame:forall ctx root prog us ds grp,
  (forall p,In p grp->exists ni,nestInstType ctx(hiAt ctx(length prog))(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  vars ctx root(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)=
    vars ctx root prog++grpHoles(length root+length prog)grp.
Proof.
  intros ctx root prog us ds grp instances;unfold vars;rewrite rev_app_distr,rev_involutive,extend_append,length_rev.
  rewrite group_extend by exact instances;apply app_assoc.
Qed.
Lemma depth:forall ctx root prog,length root=hiAt ctx 0->length(vars ctx root prog)=hiAt ctx(length prog).
Proof. intros ctx root prog size;rewrite length_vars,size;unfold hiAt;lia. Qed.
Lemma root_prefix:forall ctx root prog,firstn(length root)(vars ctx root prog)=root.
Proof. intros;unfold vars;rewrite firstn_app,firstn_all,Nat.sub_diag;cbn;apply app_nil_r. Qed.
End SourceStackBindings.
Print Assumptions SourceStackBindings.frame.
