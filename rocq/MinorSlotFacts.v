(** The unique minor selected by classMinorSlot is the one used by the
    generated rule. Its actual generated prefix binder has minorTy for
    the uniquely named constructor selected from the class's constructor
    list. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockHoleFacts ClassFieldBounds GeneratedLambdaReading.
Import ListNotations.
Unset Implicit Arguments.
Module MinorSlotFacts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem minor_unique:forall rd c ctor pos ihs,classMinorSlot rd c ctor=ret(pos,ihs)->
  forall pos' ihs',nth_error(readSlots rd)pos'=Some(Minor c ctor ihs')->pos'=pos /\ ihs'=ihs.
Proof.
  intros rd c ctor pos ihs hr pos' ihs' hs;unfold classMinorSlot in hr.
  match type of hr with context[filterMap ?f ?xs]=>remember(filterMap f xs)as ys eqn:hy end.
  destruct ys as[|[q qs]ys];try discriminate;destruct ys;try discriminate;inversion hr;subst q qs.
  assert(hin:In(pos',ihs')(filterMap(fun s=>match nth_error(readSlots rd)s with
    Some(Minor c' ctor' ihs'')=>if(c'=?c)&&Name_eqb ctor' ctor then Some(s,ihs'')else None|_=>None end)(seq 0(length(readSlots rd))))).
  { apply ClassFieldBounds.filterMap_In;exists pos';split.
    - apply in_seq;assert(pos'<length(readSlots rd))by(apply nth_error_Some;rewrite hs;discriminate);lia.
    - rewrite hs,Nat.eqb_refl,Name_eqb_refl;reflexivity. }
  rewrite <-hy in hin;destruct hin as[he|[]];inversion he;auto.
Qed.
Theorem find_ctor_unique:forall xs,NoDup(map(fun x=>cv_name(ctorVal x))xs)->forall x,In x xs->
  find(fun x'=>Name_eqb(cv_name(ctorVal x'))(cv_name(ctorVal x)))xs=Some x.
Proof.
  induction xs as[|a xs ih];intros hn x hx;[contradiction|].
  inversion hn as[|? ? hnot hnodup];subst;destruct hx as[<-|hx].
  - cbn[find];rewrite Name_eqb_refl;reflexivity.
  - cbn[find];destruct(Name_eqb(cv_name(ctorVal a))(cv_name(ctorVal x)))eqn:he.
    + apply Name_eqb_eq in he;exfalso;apply hnot;rewrite he;exact(in_map(fun q=>cv_name(ctorVal q))xs x hx).
    + exact(ih hnodup x hx).
Qed.
Theorem prefix_minor:forall g pre s c name ihs x,prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  nth_error(genSlots g)s=Some(Minor c name ihs)->
  find(fun x'=>Name_eqb(cv_name(ctorVal x'))name)(nth c(genCtors g)[])=Some x->
  exists ty,nth_error pre(genNumParams g+s)=Some ty /\ minorTy g c x(genNumParams g+s)=Some ty.
Proof.
  intros g pre s c name ihs x hr hp hs hx;unfold prefixBinders in hr;
    destruct(optionMapM _ _)as[bs|]eqn:hbs;try discriminate;inversion hr;subst pre.
  destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hbs)as[hlen hrows].
  assert(hsbound:s<length(genSlots g))by(apply nth_error_Some;rewrite hs;discriminate).
  assert(hseq:nth_error(seq 0(length(genSlots g)))s=Some s).
  { rewrite nth_error_seq;assert(hb:(s <? length(genSlots g))=true)by(apply Nat.ltb_lt;exact hsbound);rewrite hb;reflexivity. }
  destruct(hrows s s hseq)as[ty[ht hcompute]];cbn beta in hcompute;rewrite(nth_error_nth _ _ defaultSlot hs),hx in hcompute.
  exists ty;split;[|exact hcompute].
  rewrite nth_error_app2 by(rewrite length_map,hp;lia);rewrite length_map,hp;replace(genNumParams g+s-genNumParams g)with s by lia;exact ht.
Qed.
Theorem checked_prefix_minor:forall g pre rd s c x ihs,
  genSlots g=readSlots rd->prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  classMinorSlot rd c(cv_name(ctorVal x))=ret(s,ihs)->
  NoDup(map(fun x'=>cv_name(ctorVal x'))(nth c(genCtors g)[]))->In x(nth c(genCtors g)[])->
  exists ty,nth_error pre(genNumParams g+s)=Some ty /\ minorTy g c x(genNumParams g+s)=Some ty.
Proof.
  intros g pre rd s c x ihs hslots hp hparams hs hu hx.
  apply(prefix_minor g pre s c(cv_name(ctorVal x))ihs x hp hparams).
  - rewrite hslots;exact(ClassFieldBounds.classMinorSlot_read _ _ _ _ _ hs).
  - exact(find_ctor_unique _ hu x hx).
Qed.
Theorem rule_uses_checked_minor:forall g recOf rlvls c x rhs rd s ihs,
  genSlots g=readSlots rd->classMinorSlot rd c(cv_name(ctorVal x))=ret(s,ihs)->classGenRule g recOf rlvls c x=Some rhs->
  exists fvs tail ws generated,
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,tail) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\
    optionFilterMapM(GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws
      (GeneratedLambdaReading.prefixVars g(length(genPrefix g)))(length(genPrefix g)))(seq 0(ctorNumFields x))=Some generated /\
    rhs=closeLams(genPrefix g++map fvarTypeD fvs)0(mkAppN(slotVar g s)(fvs++generated)).
Proof.
  intros g recOf rlvls c x rhs rd s ihs hslots hm hg.
  destruct(GeneratedLambdaReading.generated_parts _ _ _ _ _ _ hg)as[tail[fvs[ws[generated[ho[hw[hgen[pos[meta[hpos hrhs]]]]]]]]]].
  rewrite hslots in hpos;destruct(minor_unique rd c(cv_name(ctorVal x))s ihs hm pos meta hpos)as[-> he].
  exists fvs,tail,ws,generated;repeat split;assumption.
Qed.
End MinorSlotFacts.
Print Assumptions MinorSlotFacts.rule_uses_checked_minor.
