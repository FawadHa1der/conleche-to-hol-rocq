(** Every LFP datum has the original constructor, restored table entry and
    generated class constructor at its exact member/local positions. This
    selection comes from the finite accepted positivity and class lists. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatBlockAccess CtorDataExtraction FlatRecordedData ClassOwnMetadata ClassMajorFacts AcceptedRecursorStages.
Import ListNotations.
Unset Implicit Arguments.
Module RecordedMinorSelection.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma triple_nth_right:forall A B D(R:A->B->D->Prop)xs ys zs,
  ConstructorDataExtraction.ListTriple R xs ys zs->forall j d,nth_error zs j=Some d->
  exists a b,nth_error xs j=Some a /\ nth_error ys j=Some b /\ R a b d.
Proof.
  intros A B D R xs ys zs ht;induction ht;intros[|j]d hd;cbn[nth_error]in hd|-*;try discriminate.
  - inversion hd;subst;exists x,y;auto.
  - exact(IHht j d hd).
Qed.
Lemma group_entry:forall ctx cs ds j ca d,nth_error cs j=Some ca->nth_error ds j=Some d->
  In(FlatRecordedData.record ctx ca d)(FlatRecordedData.group ctx cs ds).
Proof.
  intros ctx cs;induction cs;intros[|d0 ds][|j]ca d hc hd;try discriminate;cbn[FlatRecordedData.group].
  - inversion hc;inversion hd;subst;left;reflexivity.
  - right;exact(IHcs ds j ca d hc hd).
Qed.
Lemma block_entry:forall ctx css dss m cs ds j ca d,
  nth_error css m=Some cs->nth_error dss m=Some ds->nth_error cs j=Some ca->nth_error ds j=Some d->
  In(FlatRecordedData.record ctx ca d)(FlatRecordedData.block ctx css dss).
Proof.
  intros ctx css;induction css;intros[|d0 dss][|m]cs ds j ca d hc hd hca hdatum;try discriminate;cbn[FlatRecordedData.block].
  - inversion hc;inversion hd;subst;apply in_or_app;left;exact(group_entry ctx cs ds j ca d hca hdatum).
  - apply in_or_app;right;exact(IHcss dss m cs ds j ca d hc hd hca hdatum).
Qed.
Lemma group_unique:forall A B(f:A->B)css,NoDup(map f(concat css))->forall m cs,nth_error css m=Some cs->NoDup(map f cs).
Proof.
  intros A B f css;induction css;intros hn[|m]cs hc;try discriminate;cbn[concat]in hn;rewrite map_app in hn.
  - inversion hc;subst;exact(NoDup_app_remove_r _ _ hn).
  - apply(IHcss(NoDup_app_remove_l _ _ hn)m cs hc).
Qed.
Section Selection.
Variables(ops:CheckerOps)(env classenv:Env)(ctx:NestCtx)(holes:list Expr)(p:InductiveBlocks.BlockShape)
  (css:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FlatBlockAccessibility.CtorDatum))
  (tys:list Expr)(rd:ClassRead)(ms:list TargetMajor)(classctors:list(list ClassCtor)).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))css outs dss.
Hypothesis classes:classesCtors ops classenv p tys rd ms 0 ms=ret classctors.
Hypothesis own:Forall(ClassOwnMetadata.Own p css(ctxParams ctx))ms.
Hypothesis coverage:ClassMajorFacts.Coverage(length(ctxNames ctx))ms.
Hypothesis unique:NoDup(map(fun ca=>cv_name(fst ca))(concat css)).
Theorem datum_selection:forall m j d,m<length(ctxNames ctx)->nth_error(nth m dss[])j=Some d->
  exists c cs cv nf recorded x pos ihs,
  majorMember(nth c ms defaultMajor)=Some m /\ nth_error css m=Some cs /\ nth_error cs j=Some(cv,nf) /\
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d /\
  In(FlatRecordedData.record ctx(cv,nf)d)(FlatRecordedData.block ctx css dss) /\
  classCtorOf ops classenv p tys rd ms c(cv,nf)=ret x /\
  classMinorSlot rd c(cv_name(ctorVal x))=ret(pos,ihs) /\
  In x(nth c classctors[]) /\ NoDup(map(fun x=>cv_name(ctorVal x))(nth c classctors[])).
Proof.
  intros m j d hm hd.
  destruct(nth_error dss m)as[ds|]eqn:hds.
  2:{ apply nth_error_None in hds;rewrite nth_overflow in hd by exact hds;destruct j;discriminate. }
  rewrite(nth_error_nth _ _ []hds)in hd.
  destruct(triple_nth_right _ _ _ _ _ _ _ alignment m ds hds)as[cs[os[hcs[hos halign]]]].
  destruct(triple_nth_right _ _ _ _ _ _ _ halign j d hd)as[[cv nf][recorded[hc[hr hmatch]]]].
  destruct(ClassMajorFacts.coverage_position _ _ coverage m hm)as[c[major[hmajor[hmember huniq]]]].
  assert(hown:majorMember(nth c ms defaultMajor)=Some m)by(rewrite(nth_error_nth _ _ defaultMajor hmajor);exact hmember).
  destruct(AcceptedRecursorStages.own_constructor ops classenv p tys rd ms classctors css(ctxParams ctx)own classes
    c m cs j cv nf hown hcs hc)as[xs[x[pos[ihs[hxs[hx[hclass[hminor hnames]]]]]]]].
  exists c,cs,cv,nf,recorded,x,pos,ihs.
  split;[exact hown|split;[exact hcs|split;[exact hc|split;[exact hmatch|split]]]].
  - exact(block_entry ctx css dss m cs ds j(cv,nf)d hcs hds hc hd).
  - split;[exact hclass|split;[exact hminor|split]].
    + rewrite(nth_error_nth _ _ []hxs);exact(nth_error_In _ _ hx).
    + rewrite(nth_error_nth _ _ []hxs),hnames;exact(group_unique _ _ _ css unique m cs hcs).
Qed.
Theorem table_unique:NoDup(map nfCtor(FlatRecordedData.block ctx css dss)).
Proof. rewrite(FlatRecordedData.block_names _ _ _ _ _ _ _ alignment);exact unique. Qed.
End Selection.
End RecordedMinorSelection.
Print Assumptions RecordedMinorSelection.datum_selection.
