(** Exact group metadata left by the executable nested-container walk.
    A fresh frame contains the whole advertised mutual block, with the
    head first, no duplicate names, and every instantiated member type. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestGroupFacts.
Import BlockInstallation BlockPositivity.
Definition eraseStep acc n:=if Name_mem n acc then acc else acc++[n].
Lemma erase_acc:forall names acc,NoDup acc->
  NoDup(fold_left eraseStep names acc) /\
  forall n,In n(fold_left eraseStep names acc)<->In n acc \/In n names.
Proof.
  induction names as[|a names ih];intros acc unique;[split;[exact unique|intro n;cbn;tauto]|].
  cbn[fold_left];unfold eraseStep;destruct(Name_mem a acc)eqn:mem.
  - destruct(ih acc unique)as[nd members];split;[exact nd|intro n;rewrite members].
    apply FormerCheckFacts.name_mem_true in mem;cbn;split;[tauto|intros[h|[->|h]];auto].
  - assert(fresh:~In a acc)by(intro ha;apply FormerCheckFacts.name_mem_true in ha;congruence).
    assert(nd:NoDup(acc++[a])).
    { apply NoDup_app;repeat split;[exact unique|constructor;[intro h;contradiction|constructor]|].
      intros x hx[he|h];[subst x;contradiction|contradiction]. }
    destruct(ih(acc++[a])nd)as[nd' members];split;[exact nd'|intro n;rewrite members,in_app_iff;cbn;tauto].
Qed.
Lemma erased:forall names,NoDup(eraseNameDups names) /\forall n,In n(eraseNameDups names)<->In n names.
Proof.
  intro names;destruct(erase_acc names[]ltac:(constructor))as[nd members].
  split;[exact nd|intro n;specialize(members n);cbn in members;tauto].
Qed.
Theorem mates:forall ctx n,NoDup(n::nestFrameMates ctx n) /\
  forall c,In c(n::nestFrameMates ctx n)<->c=n \/In c(nestBlockOf ctx n).
Proof.
  intros ctx n;destruct(erased(nestBlockOf ctx n))as[nd members];split.
  - constructor.
    + intro hi;apply filter_In in hi as[hi keep];apply negb_true_iff in keep;rewrite Name_eqb_refl in keep;discriminate.
    + apply NoDup_filter;exact nd.
  - intro c;cbn[In];unfold nestFrameMates;rewrite filter_In,members;split.
    + intros[he|[hc different]];[left;symmetry;exact he|right;exact hc].
    + intros[->|hc];[left;reflexivity|].
      destruct(Name_eqb c n)eqn:he;[left;apply Name_eqb_eq in he;symmetry;exact he|right;split;[exact hc|reflexivity]].
Qed.
Theorem grow:forall ctx names hi us ds grp out,
  nestGrowGroup ctx hi us ds names grp=ret out->exists added,
  out=grp++added /\map fst added=names /\
  Forall(fun p=>exists ni,nestInstType ctx hi(mkNestKey(fst p)us ds)=ret(ni,snd p))added.
Proof.
  intros ctx names;induction names as[|n names ih];intros hi us ds grp out run;cbn[nestGrowGroup]in run.
  - inversion run;subst out;exists[];rewrite app_nil_r;repeat split;constructor.
  - apply bind_ok in run as[[ni ty][check run]].
    destruct(ih hi us ds(grp++[(n,ty)])out run)as[tail[equal[names_eq typed]]].
    exists((n,ty)::tail);split.
    + rewrite equal,<-app_assoc;reflexivity.
    + split;[cbn[map];rewrite names_eq;reflexivity|constructor;[exists ni;exact check|exact typed]].
Qed.
Theorem group:forall ctx n hi us ds cty grp ni,
  nestInstType ctx hi(mkNestKey n us ds)=ret(ni,cty)->
  nestGrowGroup ctx hi us ds(nestFrameMates ctx n)[(n,cty)]=ret grp->
  hd_error grp=Some(n,cty) /\map fst grp=n::nestFrameMates ctx n /\NoDup(map fst grp) /\
  (forall c,In c(map fst grp)<->c=n \/In c(nestBlockOf ctx n)) /\
  Forall(fun p=>exists ni,nestInstType ctx hi(mkNestKey(fst p)us ds)=ret(ni,snd p))grp.
Proof.
  intros ctx n hi us ds cty grp ni head run.
  destruct(grow ctx _ hi us ds[(n,cty)]grp run)as[tail[-> [names typed]]].
  cbn[List.app map hd_error];rewrite names;split;[reflexivity|split;[reflexivity|]].
  destruct(mates ctx n)as[unique members];split;[exact unique|split;[exact members|]].
  constructor;[exists ni;exact head|exact typed].
Qed.
End NestGroupFacts.
Print Assumptions NestGroupFacts.group.
