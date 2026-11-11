(** Exact source annotations for reached nested groups. Group holes are
    numbered after the existing context, while their parameter expressions
    may be arbitrary expressions over that context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts MajorPreparation
  SourceFrame SourceConstants SourceVariableBindings SourceOpenBindings HoleBindingSyntax
  CachedStoredFrames NestCrestFrames CrestBindingSyntax NestedPosDeriv NestedGroupValuation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSourceBindings.
Import BlockInstallation BlockPositivity SourceFrame SourceVariableBindings SourceOpenBindings.
Lemma instantiate_known:forall ds e ty vars,
  instPisWith ds e=Some ty->Known vars e->Forall(Known vars)ds->Known vars ty.
Proof.
  induction ds as[|a ds IH];intros e ty vars run known args.
  - inversion run;subst;exact known.
  - inversion args;subst;destruct e;cbn[instPisWith]in run;try discriminate.
    apply(IH _ _ vars run);[|assumption].
    apply known_instantiate;[exact(proj2(proj1(known_app vars e1 e2)known))|assumption].
Qed.
Theorem annotation:forall vars ds ks us raw ty,
  hasFvar raw=false->bvarBound raw=0->Forall(Frame(length vars))ds->Forall(Known vars)ds->
  instPisWith ds(instantiateLevels ks us raw)=Some ty->Frame(length vars)ty/\Known vars ty.
Proof.
  intros vars ds ks us raw ty closed bounded frames args run;split.
  - apply(NestCrestFrames.instantiate _ _ _ _ frames(CachedStoredFrames.closed_levels _ _ _ _ closed bounded)run).
  - apply(instantiate_known _ _ _ vars run);[|exact args].
    intros i t inside;rewrite(SourceConstants.closed_leaves _ ltac:(rewrite CachedStoredFrames.levels_fvar;exact closed))in inside;contradiction.
Qed.
Lemma holes_length:forall hi grp,length(NestedPositivity.grpHoles hi grp)=length grp.
Proof. intros;unfold NestedPositivity.grpHoles,mapIdx;rewrite length_map,length_combine,length_seq;lia. Qed.
Theorem append:forall vars grp,Bound vars->
  (forall p,In p grp->Frame(length vars)(snd p)/\Known vars(snd p))->
  Bound(vars++NestedPositivity.grpHoles(length vars)grp).
Proof.
  intros vars grp old rows i h found;destruct(Nat.lt_ge_cases i(length vars))as[before|after].
  - rewrite nth_error_app1 in found by exact before.
    destruct(old i h found)as[ty[-> [frame known]]];exists ty;split;[reflexivity|split;[exact frame|apply known_append;exact known]].
  - rewrite nth_error_app2 in found by exact after.
    assert(bound:i-length vars<length grp).
    { rewrite <-holes_length with(hi:=length vars);apply nth_error_Some;rewrite found;discriminate. }
    destruct(nth_error grp(i-length vars))as[p|]eqn:entry;[|apply nth_error_None in entry;lia].
    rewrite(NestedGroupValuation.hole_at(length vars)grp _ p entry)in found;inversion found;subst h.
    replace(length vars+(i-length vars))with i by lia;exists(snd p);split;[reflexivity|].
    destruct(rows p(nth_error_In _ _ entry))as[frame known];split.
    + apply(HoleBindingSyntax.frame_mono(length vars));assumption.
    + apply known_append;exact known.
Qed.
Theorem crest:forall vars grp ds names us ks raw result,
  Bound vars->(forall p,In p grp->Frame(length vars)(snd p)/\Known vars(snd p))->
  Forall(Frame(length vars))ds->Forall(Known vars)ds->length names=length grp->hasFvar raw=false->bvarBound raw=0->
  nestCrest names us ds(NestedPositivity.grpHoles(length vars)grp)(instantiateLevels ks us raw)=Some result->
  Frame(length vars+length grp)result/\Known(vars++NestedPositivity.grpHoles(length vars)grp)result.
Proof.
  intros vars grp ds names us ks raw result old rows frames args count closed bounded run.
  pose proof(append vars grp old rows)as bindings.
  assert(no_free:fvarRange(instantiateLevels ks us raw)=0).
  { pose proof(SourceConstants.closed_scoped(instantiateLevels ks us raw)0
      ltac:(rewrite CachedStoredFrames.levels_fvar;exact closed))as scope.
    pose proof(wscoped_range _ _ scope);lia. }
  assert(no_bound:bvarBound(instantiateLevels ks us raw)=0)by(rewrite CachedStoredFrames.levels_bound;exact bounded).
  assert(size:length names=length(NestedPositivity.grpHoles(length vars)grp))by(rewrite holes_length;exact count).
  assert(known:Known(vars++NestedPositivity.grpHoles(length vars)grp)result).
  { apply(CrestBindingSyntax.known names us ds(NestedPositivity.grpHoles(length vars)grp)(instantiateLevels ks us raw)result _ size ltac:(lia)no_bound);[|exact run].
    intros h member;apply in_app_iff in member as[member|member].
    - apply known_append;exact(proj1(Forall_forall _ _)args h member).
    - apply(self _ bindings h);apply in_app_iff;right;exact member. }
  split;[|exact known].
  rewrite <-holes_length with(hi:=length vars),<-length_app;apply known_frame.
  - intros i ty found;destruct(bindings i(EFVar i ty)found)as[t[equal[frame _]]];inversion equal;subst;exact frame.
  - exact known.
  - apply(CrestBindingSyntax.bounded names us ds(NestedPositivity.grpHoles(length vars)grp)(instantiateLevels ks us raw)result ltac:(lia)no_bound);[|exact run].
    intros h member;apply in_app_iff in member as[member|member].
    + exact(proj1(proj2(proj1(Forall_forall _ _)frames h member))).
    + unfold NestedPositivity.grpHoles,mapIdx in member;apply in_map_iff in member as[[i p][<- inside]];reflexivity.
Qed.
End NestedSourceBindings.
Print Assumptions NestedSourceBindings.crest.
