(** Sufficient lookup facts for reindexing a recorded positivity context.
    All three requirements are syntactic: inductive records are unchanged,
    advertised external constructor names already resolve, and external
    mutual blocks do not include a new member of the current block. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv
  NestedContextReindex NestGroupFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestedContextLookup.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Extends(old next:Name->option ConstantInfo):=
  forall n ci,old n=Some ci->next n=Some ci.
Definition NoNewInd(old next:Name->option ConstantInfo):=
  forall n cv caps,next n=Some(CIInd cv caps)->old n=Some(CIInd cv caps).
Lemma ind_view:forall old next,Extends old next->NoNewInd old next->forall n,
  NestedContextReindex.indView(old n)=NestedContextReindex.indView(next n).
Proof.
  intros old next growth back n;destruct(old n)as[ci|]eqn:ho.
  - rewrite(growth n ci ho);reflexivity.
  - destruct(next n)as[ci|]eqn:hn;[destruct ci|];try reflexivity.
    pose proof(back n val caps hn);congruence.
Qed.
Section Lookups.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Hypothesis growth:Extends(ctxFind ctx)find.
Hypothesis no_new:NoNewInd(ctxFind ctx)find.
Hypothesis complete:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->
  Name_mem n(ctxNames ctx)=false->Forall(fun c=>exists ci,ctxFind ctx c=Some ci)(caps_ctors caps).
Hypothesis separated:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->
  Name_mem n(ctxNames ctx)=false->n<>quotName->Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps).
Lemma filter:forall n cs,Forall(fun c=>exists ci,ctxFind ctx c=Some ci)cs->
  filterMap(fun c=>optionBind(ctxFind ctx c)(nestCtorEntry n))cs=
  filterMap(fun c=>optionBind(find c)(nestCtorEntry n))cs.
Proof.
  intros n cs members;induction members as[|c cs [ci found] rest ih];[reflexivity|].
  cbn[filterMap];rewrite found,(growth c ci found),ih;reflexivity.
Qed.
Theorem container:forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer next n.
Proof.
  intros n outside;unfold nestContainer;cbn[NestedContextReindex.withFind ctxFind].
  destruct(ctxFind ctx n)as[ci|]eqn:old.
  - rewrite(growth n ci old);destruct ci;try reflexivity.
    rewrite(filter n(caps_ctors caps)(complete n val caps old outside));reflexivity.
  - destruct(find n)as[ci|]eqn:now;[destruct ci|];try reflexivity.
    pose proof(no_new n val caps now);congruence.
Qed.
Lemma mates_outside:forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall c,
  In c(n::nestFrameMates ctx n)->Name_mem c(ctxNames ctx)=false.
Proof.
  intros n outside nq c member;apply(proj2(NestGroupFacts.mates ctx n)c)in member as[->|member];[exact outside|].
  unfold nestBlockOf in member;destruct(ctxFind ctx n)as[ci|]eqn:found;[destruct ci|];try contradiction.
  exact(proj1(Forall_forall _ _)(separated n val caps found outside nq)c member).
Qed.
Lemma group:forall names,Forall(fun n=>Name_mem n(ctxNames ctx)=false)names->forall np,
  groupCtors ctx np names=groupCtors next np names.
Proof.
  intros names outside;induction outside as[|n names hn ht ih];intro np;[reflexivity|].
  cbn[groupCtors];rewrite(container n hn),ih;reflexivity.
Qed.
Theorem group_mates:forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,
  groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors next np(n::nestFrameMates ctx n).
Proof. intros n outside nq np;apply group;apply Forall_forall;intros c hc;exact(mates_outside n outside nq c hc). Qed.
Theorem derivation:forall ops env j ts,PosD ops env ctx j ts->PosD ops env next j ts.
Proof.
  intros;apply NestedContextReindex.derivation;[apply ind_view;assumption|exact container|exact group_mates|assumption].
Qed.
End Lookups.
End NestedContextLookup.
Print Assumptions NestedContextLookup.derivation.
