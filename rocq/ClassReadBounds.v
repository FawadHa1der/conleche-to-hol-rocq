(** Every class reference read from a motive variable names an actual
    earlier motive. These bounds are derived from the executable reader,
    including its induction-hypothesis scan; no default class is admitted
    by an unchecked natural-number reference. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module ClassReadBounds.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition SlotBound n s:=match s with Motive _=>True|Minor c _ ihs=>c<n /\ Forall(fun q=>snd q<n)ihs end.
Definition motiveCount ss:=length(filter isMotive ss).
Lemma findNatIdx_bound:forall ns p c,findNatIdx ns p=Some c->c<length ns.
Proof.
  induction ns as[|a ns ih];intros p c hr;[discriminate|];cbn[findNatIdx]in hr.
  destruct(a=?p);[inversion hr;subst;simpl;lia|].
  destruct(findNatIdx ns p)as[q|]eqn:hq;[inversion hr;subst;simpl;specialize(ih p q hq);lia|discriminate].
Qed.
Theorem classOfMotiveVar_bound:forall np motPos p c,classOfMotiveVar np motPos p=Some c->c<length motPos.
Proof. intros np motPos p c hr;unfold classOfMotiveVar in hr;destruct(np<=?p);[eapply findNatIdx_bound;exact hr|discriminate]. Qed.
Lemma filterMap_Forall:forall A D(f:A->option D)(P:D->Prop)xs,
  (forall x y,In x xs->f x=Some y->P y)->Forall P(filterMap f xs).
Proof.
  intros A D f P xs;induction xs as[|x xs ih];intro hp;[constructor|].
  cbn[filterMap];destruct(f x)as[y|]eqn:hy.
  - constructor;[exact(hp x y(or_introl eq_refl)hy)|].
    apply ih;intros a b ha hab;exact(hp a b(or_intror ha)hab).
  - apply ih;intros a b ha hab;exact(hp a b(or_intror ha)hab).
Qed.
Theorem classReadMinor_bound:forall np motPos d dom s,
  classReadMinor np motPos d dom=Some s->SlotBound(length motPos)s.
Proof.
  intros np motPos d dom s hr;unfold classReadMinor in hr.
  destruct(openPisAtFvars _ _ _)as[[fvs concl]|]eqn:ho;try discriminate;cbn[optionBind fst snd]in hr.
  destruct(getAppFn concl)eqn:hh;try discriminate.
  destruct(classOfMotiveVar np motPos n)as[c|]eqn:hc;try discriminate;cbn[optionBind]in hr.
  destruct(lastOpt(getAppArgs concl))as[a|]eqn:ha;try discriminate;cbn[optionBind]in hr.
  destruct(getAppFn a)eqn:hhead;try discriminate;inversion hr;subst s;clear hr.
  split;[eapply classOfMotiveVar_bound;exact hc|].
  apply filterMap_Forall;intros q y hq hy.
  destruct(getAppFn(piResult(fvarTypeD(nth q fvs defaultExpr))))eqn:ht;try discriminate.
  destruct(classOfMotiveVar np motPos n1)as[t|]eqn:hcls;try discriminate;cbn[optionBind]in hy.
  destruct(lastOpt(getAppArgs(piResult(fvarTypeD(nth q fvs defaultExpr)))))as[v|]eqn:hv;try discriminate;cbn[optionBind]in hy.
  destruct(getAppFn v)eqn:hfv;try discriminate;destruct(d<=?n2);try discriminate;inversion hy;subst y;cbn[snd].
  eapply classOfMotiveVar_bound;exact hcls.
Qed.
Lemma SlotBound_mono:forall n m,n<=m->forall s,SlotBound n s->SlotBound m s.
Proof.
  intros n m hnm[ck|c ctor ihs]hs;[exact I|];destruct hs as[hc hs];split;[lia|].
  apply Forall_forall;intros q hq;rewrite Forall_forall in hs;specialize(hs q hq);lia.
Qed.
Theorem classReadSlots_bound:forall n nPc np motPos d e ss,
  classReadSlots nPc np n motPos d e=Some ss->Forall(SlotBound(length motPos+motiveCount ss))ss.
Proof.
  induction n as[|n ih];intros nPc np motPos d e ss hr;cbn[classReadSlots]in hr.
  - inversion hr;constructor.
  - destruct e;try discriminate.
    match type of hr with optionBind ?q _=Some _=>destruct q as[slot|]eqn:hs end;try discriminate.
    assert(hslot:SlotBound(length motPos)slot).
    { destruct(piResult e1)eqn:hp;try(exact(classReadMinor_bound np motPos d e1 slot hs)).
      destruct(lastOpt(fst(InductiveBlocks.piBinders e1)))as[v|]eqn:hv;try discriminate;
        cbn[optionBind]in hs;destruct(getAppFn v);try discriminate;inversion hs;exact I. }
    cbn[optionBind]in hr.
    destruct(classReadSlots nPc np n(match slot with Motive _=>motPos++[d-np]|_=>motPos end)
      (S d)(instantiate1 e2(EFVar d e1)0))as[rest|]eqn:hrest;try discriminate.
    cbn[optionBind]in hr;inversion hr;subst ss;clear hr.
    destruct slot as[ck|c ctor ihs].
    + change(Forall(SlotBound(length motPos+S(motiveCount rest)))(Motive ck::rest)).
      constructor;[exact I|].
      specialize(ih _ _ _ _ _ _ hrest);rewrite length_app in ih;cbn[length]in ih.
      replace(length motPos+S(motiveCount rest))with(length motPos+1+motiveCount rest)by lia;exact ih.
    + change(Forall(SlotBound(length motPos+motiveCount rest))(Minor c ctor ihs::rest)).
      constructor;[apply(SlotBound_mono(length motPos)(length motPos+motiveCount rest));[lia|exact hslot]|exact(ih _ _ _ _ _ _ hrest)].
Qed.
Lemma motivePositions_length:forall ss,
  length(filter(fun s=>match nth_error ss s with Some(Motive _)=>true|_=>false end)(seq 0(length ss)))=motiveCount ss.
Proof.
  intro ss;unfold motiveCount.
  assert(h:forall base xs,length(filter(fun i=>match nth_error xs(i-base)with Some(Motive _)=>true|_=>false end)(seq base(length xs)))=
    length(filter isMotive xs)).
  { intros base xs;revert base;induction xs as[|s xs ih];intro base;[reflexivity|].
    cbn[seq length filter];rewrite Nat.sub_diag;cbn[nth_error].
    assert(he:filter(fun i=>match nth_error(s::xs)(i-base)with Some(Motive _)=>true|_=>false end)(seq(S base)(length xs))=
      filter(fun i=>match nth_error xs(i-S base)with Some(Motive _)=>true|_=>false end)(seq(S base)(length xs))).
    { apply filter_ext_in;intros i hi;apply in_seq in hi;replace(i-base)with(S(i-S base))by lia;reflexivity. }
    destruct s;cbn[filter isMotive];rewrite he;cbn[length];rewrite ih;reflexivity. }
  specialize(h 0 ss).
  assert(he:filter(fun i=>match nth_error ss(i-0)with Some(Motive _)=>true|_=>false end)(seq 0(length ss))=
    filter(fun i=>match nth_error ss i with Some(Motive _)=>true|_=>false end)(seq 0(length ss))).
  { apply filter_ext;intro i;rewrite Nat.sub_0_r;reflexivity. }
  rewrite he in h;exact h.
Qed.
Lemma optionMapM_Forall:forall A D(f:A->option D)(P:D->Prop)xs ys,
  optionMapM f xs=Some ys->(forall x y,In x xs->f x=Some y->P y)->Forall P ys.
Proof.
  intros A D f P xs;induction xs as[|x xs ih];intros ys hr hp;cbn[optionMapM]in hr.
  - inversion hr;constructor.
  - destruct(f x)as[y|]eqn:hy;try discriminate;destruct(optionMapM f xs)as[rest|]eqn:hrest;try discriminate.
    inversion hr;subst ys;constructor;[exact(hp x y(or_introl eq_refl)hy)|].
    apply(ih rest eq_refl);intros a b ha hab;exact(hp a b(or_intror ha)hab).
Qed.
Lemma classes_length:forall ss rs,length(classes(mkClassRead ss rs))=motiveCount ss.
Proof. intros ss rs;unfold classes,motiveCount;cbn[readSlots];induction ss as[|s ss ih];[reflexivity|destruct s;simpl;congruence]. Qed.
Theorem classRead_bound:forall np nPc recs rd,classRead np nPc recs=Some rd->
  Forall(SlotBound(length(classes rd)))(readSlots rd) /\ Forall(fun c=>c<length(classes rd))(readClasses rd).
Proof.
  intros np nPc recs rd hr;unfold classRead in hr.
  destruct(hd_error recs)as[rc|]eqn:hrec;try discriminate;cbn[optionBind]in hr.
  destruct(openPisAtFvars _ _ _)as[[fvs tail]|]eqn:ho;try discriminate;cbn[optionBind snd]in hr.
  destruct(classReadSlots _ _ _ _ _ _)as[ss|]eqn:hs;try discriminate;cbn[optionBind]in hr.
  destruct(optionMapM _ _)as[cs|]eqn:hc;try discriminate;inversion hr;subst rd;rewrite classes_length;split.
  - exact(classReadSlots_bound _ _ _ _ _ _ _ hs).
  - eapply optionMapM_Forall;[exact hc|];intros rc0 c hin hread;cbn beta in hread.
    destruct(openPisAtFvars(S(InductiveBlocks.rs_mI rc0))(cv_type(InductiveBlocks.rs_cvR rc0))0)as[[vs leaf]|]eqn:hopen;try discriminate;cbn[optionBind snd]in hread.
    destruct(getAppFn leaf)eqn:hh;try discriminate.
    apply classOfMotiveVar_bound in hread;rewrite motivePositions_length in hread;exact hread.
Qed.
End ClassReadBounds.
Print Assumptions ClassReadBounds.classRead_bound.
