(** The positivity context observes inductive declarations and the already
    advertised constructors of external families. Installing constructors
    can change other lookups, including constructors of the current block.
    This module transports only the observations made by the derivation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv
  SourceNodeRuns NestedPosRecords.
Import ListNotations.
Unset Implicit Arguments.
Module NestedContextReindex.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition withFind(ctx:NestCtx)(find:Name->option ConstantInfo):NestCtx:=
  mkNestCtx(ctxNames ctx)(ctxLps ctx)(ctxNumParams ctx)(ctxNumIndices ctx)
    (ctxParams ctx)(ctxSort ctx)find.
Definition indView(ci:option ConstantInfo):option(ConstantVal*IndCaps):=
  match ci with Some(CIInd cv caps)=>Some(cv,caps)|_=>None end.
Section Observations.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(withFind ctx find).
Hypothesis inds:forall n,indView(ctxFind ctx n)=indView(find n).
Lemma inst_type:forall hi key,nestInstType ctx hi key=nestInstType next hi key.
Proof.
  intros hi key;pose proof(inds(keyName key))as same;unfold indView in same.
  unfold nestInstType;cbn[withFind ctxFind ctxNames ctxNumParams ctxSort].
  destruct(ctxFind ctx(keyName key))as[ci|];[destruct ci|];
    destruct(find(keyName key))as[ci'|];try destruct ci';try discriminate;try reflexivity;
    inversion same;subst;reflexivity.
Qed.
Lemma block:forall n,nestBlockOf ctx n=nestBlockOf next n.
Proof.
  intro n;pose proof(inds n)as same;unfold indView in same.
  unfold nestBlockOf;cbn[withFind ctxFind].
  destruct(ctxFind ctx n)as[ci|];[destruct ci|];
    destruct(find n)as[ci'|];try destruct ci';try discriminate;try reflexivity;
    inversion same;subst;reflexivity.
Qed.
Lemma mates:forall n,nestFrameMates ctx n=nestFrameMates next n.
Proof. intro n;unfold nestFrameMates;rewrite block;reflexivity. Qed.
Lemma arity:forall n,nestArity ctx n=nestArity next n.
Proof.
  intro n;pose proof(inds n)as same;unfold indView in same.
  unfold nestArity;cbn[withFind ctxFind].
  destruct(ctxFind ctx n)as[ci|];[destruct ci|];
    destruct(find n)as[ci'|];try destruct ci';try discriminate;try reflexivity;
    inversion same;subst;reflexivity.
Qed.
Lemma holes:nestHoles ctx=nestHoles next.
Proof.
  unfold nestHoles;cbn[withFind ctxNames ctxFind ctxNumParams ctxParams].
  assert(each:forall mm,
    (match ctxFind ctx(nth mm(ctxNames ctx)NAnon)with
    |Some(CIInd cv _)=>option_map(EFVar(ctxNumParams ctx+mm))(instPisWith(ctxParams ctx)(cv_type cv))|_=>None end)=
    (match find(nth mm(ctxNames ctx)NAnon)with
    |Some(CIInd cv _)=>option_map(EFVar(ctxNumParams ctx+mm))(instPisWith(ctxParams ctx)(cv_type cv))|_=>None end)).
  { intro mm;pose proof(inds(nth mm(ctxNames ctx)NAnon))as same;unfold indView in same.
    destruct(ctxFind ctx(nth mm(ctxNames ctx)NAnon))as[ci|];[destruct ci|];
    destruct(find(nth mm(ctxNames ctx)NAnon))as[ci'|];try destruct ci';try discriminate;try reflexivity;
    inversion same;subst;reflexivity. }
  generalize(seq 0(length(ctxNames ctx)));intro xs;induction xs;[reflexivity|].
  cbn[optionMapM];rewrite each,IHxs;reflexivity.
Qed.
Lemma seed_leaves:forall x,SeedLeaves ctx x<->SeedLeaves next x.
Proof. intro x;unfold SeedLeaves;cbn[withFind ctxParams];rewrite <-holes;reflexivity. Qed.
Lemma hole_image:forall prog,nestHoleImg ctx prog=nestHoleImg next prog.
Proof.
  intro prog;induction prog;cbn[nestHoleImg withFind ctxNames ctxLps ctxParams ctxNumParams hiAt];
    [reflexivity|rewrite IHprog;reflexivity].
Qed.
Lemma ctor_record:forall prog hi us ds cv nds cur,
  nestCtorNf ctx prog hi us ds cv nds cur=nestCtorNf next prog hi us ds cv nds cur.
Proof. intros;unfold nestCtorNf;rewrite hole_image;reflexivity. Qed.
Hypothesis containers:forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer next n.
Hypothesis group_containers:forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,
  groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors next np(n::nestFrameMates ctx n).
Theorem derivation:forall ops env j ts,PosD ops env ctx j ts->PosD ops env next j ts.
Proof.
  intros ops env j ts derived;induction derived.
  - eapply (@pos_const ops env next);exact H||exact H0.
  - eapply (@pos_pi ops env next);[exact H|exact H0|exact H1|exact IHderived].
  - eapply (@pos_hole ops env next);try eassumption.
  - eapply (@pos_frame_hole ops env next);try eassumption.
    rewrite <-arity;exact H6.
  - eapply (@pos_cont_new ops env next);try eassumption.
    + rewrite <-containers by exact H2;exact H3.
    + rewrite <-inst_type;exact H9.
  - eapply (@pos_cont_hit ops env next);try eassumption.
    + rewrite <-containers by exact H2;exact H3.
    + rewrite <-inst_type;exact H9.
  - eapply (@pos_frame ops env next);try eassumption.
    + destruct H2 as [cs0 found];exists cs0;rewrite <-containers by exact H0;exact found.
    + intros p member;destruct(H4 p member)as[ni run];exists ni;rewrite <-inst_type;exact run.
    + intros p member;rewrite <-block;exact(H5 p member).
    + rewrite <-mates;exact H6.
    + rewrite H6,<-group_containers by assumption;rewrite <-H6;exact H7.
  - constructor.
  - eapply (@pos_ctors_cons ops env next);try eassumption.
  - constructor.
  - eapply (@pos_tele_cons ops env next);eassumption.
  - eapply (@pos_seed ops env next);try eassumption.
    + rewrite <-containers by exact H;exact H1.
    + intros x member;apply(proj1(seed_leaves x));exact(H4 x member).
Qed.
End Observations.
Theorem derivation_iff:forall ctx find,
  (forall n,indView(ctxFind ctx n)=indView(find n))->
  (forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer(withFind ctx find)n)->
  (forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors(withFind ctx find)np(n::nestFrameMates ctx n))->
  forall ops env j ts,PosD ops env ctx j ts<->PosD ops env(withFind ctx find) j ts.
Proof.
  intros ctx find inds containers group_containers ops env j ts;split;[apply derivation;assumption|].
  intro derived.
  assert(back:withFind(withFind ctx find)(ctxFind ctx)=ctx)by(destruct ctx;reflexivity).
  rewrite <-back.
  apply(derivation(withFind ctx find)(ctxFind ctx)).
  - intro n;cbn[withFind ctxFind];symmetry;apply inds.
  - intros n outside;rewrite back;cbn[withFind ctxNames]in outside;symmetry;apply containers;exact outside.
  - intros n outside nq np;rewrite back,<-(mates ctx find inds);cbn[withFind ctxNames]in outside;symmetry;apply group_containers;assumption.
  - exact derived.
Qed.
End NestedContextReindex.
Print Assumptions NestedContextReindex.derivation.
