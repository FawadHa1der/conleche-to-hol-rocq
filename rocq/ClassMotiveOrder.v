(** Source class reading only resolves motives already encountered. The
    exact selected motive positions therefore precede each minor, also
    for the recursive-field classes retained by classCtorOf. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassReadBounds ClassFieldBounds ClassCtorFacts MotiveSlotFacts MinorSlotFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassMotiveOrder.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck ClassReadBounds.
Definition Ordered n ss:=forall i s,nth_error ss i=Some s->SlotBound(n+motiveCount(firstn i ss))s.
Theorem slots_ordered:forall n nPc np motPos d e ss,
  classReadSlots nPc np n motPos d e=Some ss->Ordered(length motPos)ss.
Proof.
  induction n as[|n ih];intros nPc np motPos d e ss hr;cbn[classReadSlots]in hr.
  - inversion hr;subst;intros[|i]s hs;discriminate.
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
    intros[|i]s hh.
    + inversion hh;subst;cbn[firstn motiveCount filter length];rewrite Nat.add_0_r;exact hslot.
    + specialize(ih _ _ _ _ _ _ hrest i s hh);destruct slot as[key|c ctor ihs].
      * cbn[firstn motiveCount filter isMotive length];rewrite length_app in ih;cbn[length]in ih.
        unfold motiveCount in ih;replace(length motPos+S(length(filter isMotive(firstn i rest))))
          with(length motPos+1+length(filter isMotive(firstn i rest)))by lia;exact ih.
      * exact ih.
Qed.
Theorem reader_ordered:forall np nPc recs rd,classRead np nPc recs=Some rd->Ordered 0(readSlots rd).
Proof.
  intros np nPc recs rd hr;unfold classRead in hr.
  destruct(hd_error recs)as[rc|]eqn:hrec;try discriminate;cbn[optionBind]in hr.
  destruct(openPisAtFvars _ _ _)as[[fvs tail]|]eqn:ho;try discriminate;cbn[optionBind snd]in hr.
  destruct(classReadSlots _ _ _ _ _ _)as[ss|]eqn:hs;try discriminate;cbn[optionBind]in hr.
  destruct(optionMapM _ _)as[cs|]eqn:hc;try discriminate;inversion hr;subst rd.
  exact(slots_ordered _ _ _ _ _ _ _ hs).
Qed.
Lemma count_mono:forall ss a b,a<=b->motiveCount(firstn a ss)<=motiveCount(firstn b ss).
Proof.
  induction ss as[|s ss ih];intros[|a][|b]hab;cbn[firstn motiveCount filter length];try lia.
  specialize(ih a b ltac:(lia));unfold motiveCount in ih;destruct(isMotive s);cbn[length];lia.
Qed.
Lemma count_prefix:forall ss p,p<=length ss->
  length(filter(fun i=>isMotive(nth i ss defaultSlot))(seq 0 p))=motiveCount(firstn p ss).
Proof.
  intros ss p hp;rewrite <-motivePositions_length,firstn_length_le by exact hp.
  f_equal;apply filter_ext_in;intros i hi;apply in_seq in hi.
  rewrite nth_error_firstn;assert(hb:(i <? p)=true)by(apply Nat.ltb_lt;lia);rewrite hb.
  assert(hib:i<length ss)by lia;rewrite(nth_error_nth' ss defaultSlot hib);destruct(nth i ss defaultSlot);reflexivity.
Qed.
Theorem motive_before:forall rd c s,c<motiveCount(firstn s(readSlots rd))->
  exists position,motiveSlot rd c=Some position /\ position<s.
Proof.
  intros rd c s hc.
  assert(hct:c<length(classes rd)).
  { destruct rd as[ss cs];rewrite classes_length;cbn[readSlots]in hc.
    assert(hle:motiveCount(firstn s ss)<=motiveCount ss).
    { unfold motiveCount;rewrite <-(firstn_skipn s ss)at 2;rewrite filter_app,length_app;lia. }
    lia. }
  destruct(MotiveSlotFacts.motiveSlot_exists rd c hct)as[position hp].
  destruct(MotiveSlotFacts.motiveSlot_read rd c position hp)as[key[hk hcount]].
  assert(hbound:position<length(readSlots rd))by(apply nth_error_Some;rewrite hk;discriminate).
  rewrite count_prefix in hcount by lia.
  exists position;split;[exact hp|].
  destruct(Nat.lt_ge_cases position s)as[hh|hh];[exact hh|].
  pose proof(count_mono(readSlots rd)s position hh);lia.
Qed.
Theorem minor_before:forall rd c ctor s ihs,Ordered 0(readSlots rd)->classMinorSlot rd c ctor=ret(s,ihs)->
  (exists position,motiveSlot rd c=Some position /\ position<s) /\
  (forall q,In q ihs->exists position,motiveSlot rd(snd q)=Some position /\ position<s).
Proof.
  intros rd c ctor s ihs ho hm.
  specialize(ho s _ (ClassFieldBounds.classMinorSlot_read _ _ _ _ _ hm));cbn[SlotBound Nat.add]in ho.
  destruct ho as[hc hi];split;[exact(motive_before rd c s hc)|].
  intros q hq;apply motive_before;rewrite Forall_forall in hi;exact(hi q hq).
Qed.
Theorem fields_before:forall ops env p tys rd ms c ca x s ihs,
  Ordered 0(readSlots rd)->classCtorOf ops env p tys rd ms c ca=ret x->
  classMinorSlot rd c(cv_name(ctorVal x))=ret(s,ihs)->
  forall i t tele,nth_error(ctorKinds x)i=Some(FieldRecursive t tele)->
  exists position,motiveSlot rd t=Some position /\ position<s.
Proof.
  intros ops env p tys rd ms c ca x s ihs horder hctor hminor i t tele hkind.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hctor)as[e0[pos[meta[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[he[hcv[hm[hopen[hfields[hagree[hdecl hx]]]]]]].
  subst x;cbn[ctorVal ctorKinds]in hminor,hkind.
  rewrite hminor in hm;inversion hm;subst pos meta.
  specialize(horder s _ (ClassFieldBounds.classMinorSlot_read _ _ _ _ _ hminor));cbn[SlotBound Nat.add]in horder.
  destruct horder as[hc hmeta].
  destruct(ClassFieldBounds.classFieldsOf_bounds p ihs 0 fvs ks(motiveCount(firstn s(readSlots rd)))hfields hmeta)as[hlen hb].
  apply motive_before;rewrite Forall_forall in hb;exact(hb _ (nth_error_In _ _ hkind)).
Qed.
Theorem checked_ordered:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Ordered 0(readSlots rd).
Proof.
  intros ops env p params ctors rd ms hr;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];
    apply bind_ok in hr as[majors[hmaj hr]];apply bind_ok in hr as[[] [hg hr]];inversion hr;subst.
  apply unwrap_ok in hread;eapply reader_ordered;exact hread.
Qed.
End ClassMotiveOrder.
Print Assumptions ClassMotiveOrder.fields_before.
Print Assumptions ClassMotiveOrder.checked_ordered.
