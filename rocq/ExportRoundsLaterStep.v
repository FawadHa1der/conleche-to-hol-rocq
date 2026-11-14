(** Every actual pending-record step preserves the full later-round invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundBuilders ExportRoundsCounterOrder ExportRoundsTagged
 ExportRoundsGood ExportRoundsRecordKeys ExportRoundsBuilder ExportRoundsBuilderShape ExportRoundsZeroLookup
 ExportRoundsZero ExportRoundsZeroShape ExportRoundsPending ExportRoundsPendingRun ExportRoundsWindow
 ExportRoundsLate ExportRoundsLineKeys ExportRoundsLater ExportRoundsLaterContext ExportRoundsLaterGood.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood
 ExportRoundsZeroLookup ExportRoundsLater ExportRoundsLaterContext.
Unset Implicit Arguments.
Module ExportRoundsLaterStep.
Lemma keep_inv G r ps s e x:RRI G r ps s->In e ps->Same x e->RRI G r ps(keep s x).
Proof. intros[Late Sub]Inside Same;split;[exact Late|eapply sub_append;eassumption]. Qed.
Theorem step_inv defaults G P W c recs off ps e s:
 ChunkCtx defaults G P W c recs off->
 ExportRoundsPending.PendI recs(length recs)ps
  (ExportRoundsZero.names(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
  (ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
  (ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))->
 In e ps->RRI G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)ps s->
 bad(step P W(ExportRoundsWindow.geo W c)recs e s)=false->
 RRI G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)ps(step P W(ExportRoundsWindow.geo W c)recs e s).
Proof.
 intros Context Pending Inside Inv;unfold step;destruct(stillBlocked W(ExportRoundsWindow.geo W c)s e).
 - intro;apply keep_inv with(e:=e);[exact Inv|exact Inside|repeat split].
 - destruct(Pending e Inside)as[Pos[KN[KL[KE Slot]]]].
   pose proof(ExportRoundsPendingRun.round0_spec defaults P(ExportRoundsWindow.c0 W)c recs
     (first_good defaults G P W c recs off Context))as[Shape Rest].
   destruct Shape as[[NI[NH NU]][[LI[LH LU]][EI[EH EU]]]].
   destruct Inv as[Late Sub];destruct Late as[NL[LL EL]].
   assert(Late:LateAll G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)s)by(exact(conj NL(conj LL EL))).
   destruct(nth_error recs(ExportRoundsZero.pos e))as[r|]eqn:Found;[destruct r|];try contradiction.
   + destruct(ExportRoundBuilders.nameOf Miss(lk P W(ExportRoundsWindow.geo W c)s e)r)as[miss|value]eqn:Built.
     * destruct miss;[intro;apply keep_inv with(e:=e);[split;assumption|exact Inside|repeat split]|discriminate].
     * intro NoBad;destruct Slot as[SlotBound[SlotLate SlotIndex]].
       assert(ValueGood:Good G i(NameValue value)).
       { eapply ExportRoundsLaterGood.entry with(defaults:=defaults)(off:=off)(s:=s)(e:=e)(r:=LRName i r)(t:=N);
          [exact Context|exact Late|exact KN|exact KL|exact KE|exact Found|reflexivity|].
         cbn[lineVal];rewrite Built;reflexivity. }
       pose proof(ExportRoundsLineKeys.key_line Name(ExportRoundsZero.names(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
         recs N(ExportRoundsZero.pos e)(LRName i r)i NI Found eq_refl)as[KeyBound Key].
       cbn[wt]in Key;rewrite<-KN in Key.
       pose proof(ExportRoundsLate.write Name G NameValue(ExportRoundsZero.names(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
        (vn s)(dn s)(ExportRoundsZero.kn e)value NU NL SlotBound SlotLate ltac:(rewrite Key;exact ValueGood))as New.
       rewrite SlotIndex in New;split;[exact (conj New(conj LL EL))|exact Sub].
   + destruct(ExportRoundBuilders.levelOf Miss(lk P W(ExportRoundsWindow.geo W c)s e)r)as[miss|value]eqn:Built.
     * destruct miss;[intro;apply keep_inv with(e:=e);[split;assumption|exact Inside|repeat split]|discriminate].
     * intro NoBad;destruct Slot as[SlotBound[SlotLate SlotIndex]].
       assert(ValueGood:Good G i(LevelValue value)).
       { eapply ExportRoundsLaterGood.entry with(defaults:=defaults)(off:=off)(s:=s)(e:=e)(r:=LRLevel i r)(t:=L);
          [exact Context|exact Late|exact KN|exact KL|exact KE|exact Found|reflexivity|].
         cbn[lineVal];rewrite Built;reflexivity. }
       pose proof(ExportRoundsLineKeys.key_line Level(ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
         recs L(ExportRoundsZero.pos e)(LRLevel i r)i LI Found eq_refl)as[KeyBound Key].
       cbn[wt]in Key;rewrite<-KL in Key.
       pose proof(ExportRoundsLate.write Level G LevelValue(ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
        (vl s)(dl s)(ExportRoundsZero.kl e)value LU LL SlotBound SlotLate ltac:(rewrite Key;exact ValueGood))as New.
       rewrite SlotIndex in New;split;[exact (conj NL(conj New EL))|exact Sub].
   + destruct(ExportRoundBuilders.exprOf Miss Fail(lk P W(ExportRoundsWindow.geo W c)s e)r)as[miss|value]eqn:Built.
     * destruct miss;[intro;apply keep_inv with(e:=e);[split;assumption|exact Inside|repeat split]|discriminate].
     * intro NoBad;destruct Slot as[SlotBound[SlotLate SlotIndex]].
       assert(ValueGood:Good G i(ExprValue value)).
       { eapply ExportRoundsLaterGood.entry with(defaults:=defaults)(off:=off)(s:=s)(e:=e)(r:=LRExpr i r)(t:=E);
          [exact Context|exact Late|exact KN|exact KL|exact KE|exact Found|reflexivity|].
         cbn[lineVal];rewrite Built;reflexivity. }
       pose proof(ExportRoundsLineKeys.key_line Expr(ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
         recs E(ExportRoundsZero.pos e)(LRExpr i r)i EI Found eq_refl)as[KeyBound Key].
       cbn[wt]in Key;rewrite<-KE in Key.
       pose proof(ExportRoundsLate.write Expr G ExprValue(ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
        (ve s)(de s)(ExportRoundsZero.ke e)value EU EL SlotBound SlotLate ltac:(rewrite Key;exact ValueGood))as New.
       rewrite SlotIndex in New;split;[exact (conj NL(conj LL New))|exact Sub].
Qed.
End ExportRoundsLaterStep.
Print Assumptions ExportRoundsLaterStep.step_inv.
