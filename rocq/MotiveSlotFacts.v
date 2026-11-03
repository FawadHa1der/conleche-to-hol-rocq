(** Motive variables refer to the corresponding actual prefix binder.
    Filtering preserves the class rank, and prefixBinders computes that
    binder with the same motiveTy call used by the recursor model. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockHoleFacts ClassReadBounds.
Import ListNotations.
Unset Implicit Arguments.
Module MotiveSlotFacts.
Import BlockInstallation BlockPositivity BlockRecursors.
Lemma filter_nth_split:forall A(f:A->bool)xs j x,nth_error(filter f xs)j=Some x->
  exists pre post,xs=pre++x::post /\ f x=true /\ length(filter f pre)=j.
Proof.
  intros A f xs;induction xs as[|a xs ih];intros j x hx;[destruct j;discriminate|].
  cbn[filter]in hx;destruct(f a)eqn:ha.
  - destruct j as[|j];cbn[nth_error]in hx.
    + inversion hx;subst;exists[],xs;repeat split;assumption||reflexivity.
    + destruct(ih j x hx)as[pre[post[->[hf hl]]]];exists(a::pre),post;split;[reflexivity|split;[exact hf|cbn[filter];rewrite ha;cbn[length];lia]].
  - destruct(ih j x hx)as[pre[post[->[hf hl]]]];exists(a::pre),post;split;[reflexivity|split;[exact hf|cbn[filter];rewrite ha;exact hl]].
Qed.
Lemma firstn_seq_exact:forall j n base,j<=n->firstn j(seq base n)=seq base j.
Proof. induction j;intros[|n]base hj;try(reflexivity||lia);cbn[firstn seq];f_equal;apply IHj;lia. Qed.
Theorem motiveSlot_read:forall rd c s,motiveSlot rd c=Some s->exists key,
  nth_error(readSlots rd)s=Some(Motive key) /\
  length(filter(fun s'=>isMotive(nth s'(readSlots rd)defaultSlot))(seq 0 s))=c.
Proof.
  intros rd c s hr;unfold motiveSlot in hr.
  destruct(filter_nth_split _ _ _ _ _ hr)as[pre[post[hseq[hpred hrank]]]].
  destruct(nth_error(readSlots rd)s)as[[key|cls ctor ihs]|]eqn:hs;try discriminate.
  exists key;split;[reflexivity|].
  assert(hlen:length pre<length(readSlots rd)).
  { pose proof(f_equal(@length nat)hseq)as hl;rewrite length_seq,length_app in hl;cbn[length]in hl;lia. }
  assert(hpos:nth_error(seq 0(length(readSlots rd)))(length pre)=Some s).
  { rewrite hseq,nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. }
  rewrite nth_error_seq in hpos;assert(hb:(length pre <? length(readSlots rd))=true)by(apply Nat.ltb_lt;exact hlen);
    rewrite hb in hpos;inversion hpos;subst s.
  assert(hpre:pre=seq 0(length pre)).
  { pose proof(f_equal(firstn(length pre))hseq)as hh;rewrite firstn_seq_exact in hh by lia;
      rewrite firstn_app,firstn_all,Nat.sub_diag in hh;cbn[firstn]in hh;rewrite app_nil_r in hh;symmetry;exact hh. }
  rewrite hpre in hrank;rewrite <-hrank;f_equal;apply filter_ext_in;intros i hi;apply in_seq in hi.
  assert(hib:i<length(readSlots rd))by lia.
  rewrite(nth_error_nth' (readSlots rd)defaultSlot hib).
  destruct(nth i(readSlots rd)defaultSlot);reflexivity.
Qed.
Theorem motiveSlot_exists:forall rd c,c<length(classes rd)->exists s,motiveSlot rd c=Some s.
Proof.
  intros rd c hc;unfold motiveSlot.
  assert(hlen:length(filter(fun s=>match nth_error(readSlots rd)s with Some(Motive _)=>true|_=>false end)(seq 0(length(readSlots rd))))=length(classes rd)).
  { rewrite ClassReadBounds.motivePositions_length;destruct rd;rewrite ClassReadBounds.classes_length;reflexivity. }
  destruct(nth_error(filter(fun s=>match nth_error(readSlots rd)s with Some(Motive _)=>true|_=>false end)(seq 0(length(readSlots rd))))c)as[s|]eqn:he.
  - exists s;reflexivity.
  - apply nth_error_None in he;lia.
Qed.
Theorem prefix_motive:forall g pre c s,prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->exists ty,
  nth_error pre(genNumParams g+s)=Some ty /\ motiveTy g c(genNumParams g+s)=Some ty.
Proof.
  intros g pre c s hr hp hs;destruct(motiveSlot_read _ _ _ hs)as[key[hslot hrank]];cbn[readSlots]in hslot,hrank.
  unfold prefixBinders in hr;destruct(optionMapM _ _)as[bs|]eqn:hbs;try discriminate;inversion hr;subst pre.
  destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hbs)as[hlen hrows].
  assert(hsbound:s<length(genSlots g))by(apply nth_error_Some;rewrite hslot;discriminate).
  assert(hseq:nth_error(seq 0(length(genSlots g)))s=Some s).
  { rewrite nth_error_seq;assert(hb:(s <? length(genSlots g))=true)by(apply Nat.ltb_lt;exact hsbound);rewrite hb;reflexivity. }
  destruct(hrows s s hseq)as[ty[ht hcompute]];cbn beta in hcompute.
  rewrite(nth_error_nth _ _ defaultSlot hslot),hrank in hcompute.
  exists ty;split;[|exact hcompute].
  rewrite nth_error_app2 by(rewrite length_map,hp;lia);rewrite length_map,hp;replace(genNumParams g+s-genNumParams g)with s by lia;exact ht.
Qed.
End MotiveSlotFacts.
Print Assumptions MotiveSlotFacts.prefix_motive.
