(** Domain-by-domain source readings transport constructed dependent
    functions and their Pi types. Equality is proved through lamV/piV
    congruence on the actual domains, without extra extensionality or
    injectivity assumptions about proof-irrelevant function spaces. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono HoleFrame FlatTeleAcc U4Slots
  InductiveValues RecursiveHypothesis GeneratedLambdaReading RestoredTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeFunctionReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping RestoredTelescopeReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem functions_congr:forall fs ws ds dt source target,
  DomainsRead cval env phi ds dt source target fs ws->forall g h,
  (forall xs,HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs->h xs=g xs)->
  MemberHoleFrames.holeFam C M H cval env phi target(FlatTelescopeAccessibility.readFields dt ws)h=
  MemberHoleFrames.holeFam C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fs)g.
Proof.
  induction fs as[|a fs ih];intros[|b ws]ds dt source target hr g h he;try contradiction.
  - exact(he[]I).
  - destruct hr as[hd hr];cbn[FlatTelescopeAccessibility.readFields MemberHoleFrames.holeFam].
    unfold ST in hd;rewrite hd;apply lamV_congr;intros x hx;apply(ih ws(S ds)(S dt)(push x source)(push x target)(hr x)).
    intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
Theorem types_congr:forall fs ws ds dt source target,
  DomainsRead cval env phi ds dt source target fs ws->forall g h,
  (forall xs,HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs->h xs=g xs)->
  RecursiveHypothesis.piArgs C M H cval env phi target(FlatTelescopeAccessibility.readFields dt ws)h=
  RecursiveHypothesis.piArgs C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fs)g.
Proof.
  induction fs as[|a fs ih];intros[|b ws]ds dt source target hr g h he;try contradiction.
  - exact(he[]I).
  - destruct hr as[hd hr];cbn[FlatTelescopeAccessibility.readFields RecursiveHypothesis.piArgs].
    unfold ST in hd;rewrite hd;apply piV_congr;intros x hx;apply(ih ws(S ds)(S dt)(push x source)(push x target)(hr x)).
    intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
Lemma piFields_args:forall fs rho leaf,
  InductiveValues.piFields C M H cval env phi rho fs leaf=
  RecursiveHypothesis.piArgs C M H cval env phi rho fs(fun xs=>leaf(HoleMonotonicity.consList xs rho)).
Proof.
  induction fs;intros rho leaf;[reflexivity|cbn[InductiveValues.piFields RecursiveHypothesis.piArgs];apply piV_congr;intros x hx;apply IHfs].
Qed.
Theorem closePi_read:forall fs dep body,
  ConstructorU4Slots.FieldsScoped dep fs->fvarRange body<=dep+length fs->forall rho,
  interp cval env phi rho(readAt dep(closeTelescope fs dep body))=
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)
    (fun xs=>interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+length fs)body)).
Proof.
  intros fs dep body hfs hb rho;rewrite ConstructorU4Slots.closeN_telescope by assumption.
  unfold ST;rewrite <-InductiveValues.piFields_interp;apply piFields_args.
Qed.
Theorem lambda_transfer:forall fs ws ds dt source target body value,
  DomainsRead cval env phi ds dt source target fs ws->ConstructorU4Slots.FieldsScoped dt ws->
  fvarRange body<=dt+length ws->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs->
    interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dt+length ws)body)=value xs)->
  interp cval env phi target(readAt dt(closeLams ws dt body))=
  MemberHoleFrames.holeFam C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fs)value.
Proof.
  intros fs ws ds dt source target body value hr hs hb he;unfold ST;
    rewrite GeneratedLambdaReading.closeLams_read by assumption;apply(functions_congr fs ws ds dt source target hr);exact he.
Qed.
Theorem type_transfer:forall fs ws ds dt source target body bound,
  DomainsRead cval env phi ds dt source target fs ws->ConstructorU4Slots.FieldsScoped dt ws->
  fvarRange body<=dt+length ws->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs->
    interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dt+length ws)body)=bound xs)->
  interp cval env phi target(readAt dt(closeTelescope ws dt body))=
  RecursiveHypothesis.piArgs C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fs)bound.
Proof. intros;rewrite closePi_read by assumption;apply(types_congr fs ws ds dt source target H0);assumption. Qed.
End Reading.
End TelescopeFunctionReading.
Print Assumptions TelescopeFunctionReading.lambda_transfer.
Print Assumptions TelescopeFunctionReading.type_transfer.
