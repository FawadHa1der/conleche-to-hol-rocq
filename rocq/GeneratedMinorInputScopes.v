(** Scope of the actual generated minor binders follows from the scoped
    generated type and closed source inputs, without a flat field model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping
  FlatPosMono U4Slots GeneratedPrefixClosed GeneratedMinorReading GeneratedMinorTypeReading
  GeneratedSlotList GeneratedRecursorTypeReading OpenTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorInputScopes.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Lemma restored:forall fvs e fields d,targetPiDomsWith fvs e=Some fields->
  Forall(Scoped d)fvs->Scoped d e->Forall(Scoped d)fields.
Proof.
  induction fvs as[|v vs ih];intros e fields d run variables scoped;cbn[targetPiDomsWith]in run.
  - inversion run;constructor.
  - destruct e;try discriminate;destruct(targetPiDomsWith vs(instantiate1 e2 v 0))as[rest|]eqn:tail;try discriminate.
    inversion run;subst fields;inversion variables as[|? ? variable more];subst.
    destruct scoped as[range closed];cbn[fvarRange bvarBound]in range,closed.
    constructor;[split;lia|apply(ih _ _ _ tail more);split].
    + apply fvarRange_instantiate1_bound;[lia|exact(proj1 variable)].
    + pose proof(bvarBound_instantiate1 e2 v 0(proj2 variable)ltac:(lia));lia.
Qed.
Theorem binders:forall g c x dep ty fvs res ws ihs,
  minorTy g c x dep=Some ty->Scoped dep ty->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  optionMapM(GeneratedMinorReading.ihType g x dep fvs ws)
    (seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  GeneratedPrefixClosed.Closed(ctorDeclared x)->GeneratedPrefixClosed.Closed(ctorWalked x)->
  ConstructorU4Slots.FieldsScoped dep(map fvarTypeD fvs++ihs).
Proof.
  intros g c x dep ty fvs res ws ihs generated bounded opened target ihRun declared walked.
  destruct(GeneratedPrefixClosed.open_closed _ _ _ _ _ opened declared)as[fieldClosed[varsClosed resultClosed]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ opened))as count.
  destruct(GeneratedPrefixClosed.target_closed _ _ _ target varsClosed walked)as[lengths fieldsClosed].
  apply(GeneratedPrefixClosed.telescope_scope _ dep(GeneratedMinorReading.conclusion g c x fvs res)).
  - apply Forall_app;split;[exact fieldClosed|].
    apply(GeneratedPrefixClosed.optionMap_closed _ _ _ _ ihRun);intros l ih inside run.
    apply in_seq in inside.
    exact(GeneratedPrefixClosed.ih_closed g x dep fvs ws l ih count ltac:(lia)varsClosed fieldsClosed ltac:(lia)run).
  - rewrite <-(GeneratedMinorTypeReading.parts_exact _ _ _ _ _ _ _ _ _ generated opened target ihRun).
    exact(proj1 bounded).
Qed.
Theorem restored_scopes:forall g x fvs res ws,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  Scoped(length(genPrefix g))(ctorWalked x)->
  Forall(Scoped(length(genPrefix g)+ctorNumFields x))ws.
Proof.
  intros g x fvs res ws opened target scoped.
  apply(restored _ _ _ _ target).
  - exact(GeneratedRecursorTypeReading.openers_scope _ _ _ _ _ opened).
  - destruct scoped;split;lia.
Qed.
End GeneratedMinorInputScopes.
Print Assumptions GeneratedMinorInputScopes.binders.
