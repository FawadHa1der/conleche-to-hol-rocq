(** The class reader's constructor comes from the recorded positivity
    table. With the actual constructor-name uniqueness guard, its walked
    type is the unique retained normal form for that source constructor. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module ClassCtorFacts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem targetMajorNfs_subset:forall ops env p tys pfvs us ds cs es out,
  targetMajorNfs ops env p tys pfvs us ds cs es=ret out->forall e,In e out->In e es.
Proof.
  intros ops env p tys pfvs us ds cs es;induction es as[|e es ih];intros out hr x hx;cbn[targetMajorNfs]in hr.
  - inversion hr;subst;contradiction.
  - apply bind_ok in hr as[rest[hrest hr]];destruct(existsb _ cs)eqn:hc.
    + apply bind_ok in hr as[ok[hok hr]];destruct ok;inversion hr;subst out.
      * destruct hx as[->|hx];[left;reflexivity|right;exact(ih rest hrest x hx)].
      * right;exact(ih rest hrest x hx).
    + inversion hr;subst out;right;exact(ih rest hrest x hx).
Qed.
Theorem classesNfs_subset:forall ops env p tys table ms out,
  classesNfs ops env p tys table ms=ret out->forall m,In m out->forall e,In e(majorNfs m)->In e table.
Proof.
  intros ops env p tys table ms;induction ms as[|m ms ih];intros out hr m0 hm e he;cbn[classesNfs]in hr.
  - inversion hr;subst;contradiction.
  - apply bind_ok in hr as[es[hes hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst out.
    destruct hm as[<-|hm].
    + exact(targetMajorNfs_subset ops env p tys _ _ _ _ table es hes e he).
    + exact(ih rest hrest m0 hm e he).
Qed.
Definition CtorRead ops env p tys rd ms c ca x:=exists e0 pos ihs fvs tail ks tyd,
  In e0(majorNfs(nth c ms defaultMajor)) /\ nfCtor e0=cv_name(fst ca) /\
  classMinorSlot rd c(cv_name(fst ca))=ret(pos,ihs) /\
  openPisAtFvars(snd ca)(nfType e0)(InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(fvs,tail) /\
  classFieldsOf p ihs 0 fvs=ret ks /\
  classFieldsAgree ops env p tys ms fvs(filter(fun e=>Name_eqb(nfCtor e)(cv_name(fst ca)))(majorNfs(nth c ms defaultMajor)))0 ks=ret tt /\
  instPisWith(majorArgs(nth c ms defaultMajor))(targetCtorAt(nth c ms defaultMajor)(fst ca))=Some tyd /\
  x=mkClassCtor(fst ca)(snd ca)ks tyd(nfType e0).
Theorem classCtorOf_read:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->CtorRead ops env p tys rd ms c ca x.
Proof.
  intros ops env p tys rd ms c ca x hr;unfold classCtorOf in hr.
  apply bind_ok in hr as[e0[he hr]];apply bind_ok in hr as[[pos ihs][hminor hr]];
    apply bind_ok in hr as[[fvs tail][ho hr]];apply bind_ok in hr as[ks[hk hr]];
    apply bind_ok in hr as[[] [ha hr]];apply bind_ok in hr as[tyd[hd hr]];inversion hr;subst x.
  apply unwrap_ok in he,ho,hd.
  assert(hin:In e0(filter(fun e=>Name_eqb(nfCtor e)(cv_name(fst ca)))(majorNfs(nth c ms defaultMajor)))).
  { destruct(filter _ _)as[|h tl]eqn:hfilter;[discriminate|inversion he;subst;left;reflexivity]. }
  apply filter_In in hin as[hin heq];apply Name_eqb_eq in heq.
  exists e0,pos,ihs,fvs,tail,ks,tyd;repeat split;assumption||reflexivity.
Qed.
Lemma names_injective:forall(es:list NestCtorNf),NoDup(map nfCtor es)->forall e e',In e es->In e' es->nfCtor e=nfCtor e'->e=e'.
Proof.
  intros es;induction es as[|h es ih];intros hn e e' he he' heq;[contradiction|].
  inversion hn as[|n ns hnot hnodup];subst;destruct he as[<-|he],he' as[<-|he'];try reflexivity.
  - exfalso;apply hnot;rewrite heq;apply in_map;exact he'.
  - exfalso;apply hnot;rewrite <-heq;apply in_map;exact he.
  - exact(ih hnodup e e' he he' heq).
Qed.
Theorem classCtorOf_walked:forall ops env p tys rd ms c ca x table entry,
  classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->
  In entry table->nfCtor entry=cv_name(fst ca)->
  ctorVal x=fst ca /\ ctorNumFields x=snd ca /\ ctorWalked x=nfType entry.
Proof.
  intros ops env p tys rd ms c ca x table entry hr hsub huniq hin hname.
  destruct(classCtorOf_read _ _ _ _ _ _ _ _ _ hr)as[e0[pos[ihs[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[he[hctor[hminor[hopen[hfields[hagree[hdecl ->]]]]]]].
  assert(heq:e0=entry)by(apply(names_injective table huniq e0 entry(hsub e0 he)hin);congruence).
  subst e0;repeat split;reflexivity.
Qed.
End ClassCtorFacts.
Print Assumptions ClassCtorFacts.classCtorOf_walked.
