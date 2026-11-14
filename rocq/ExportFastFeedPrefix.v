(** A feed processes a fixed prefix of complete lines. Its carried suffix has
    no newline, and every future extension is parsed from exactly the returned
    state and line count. No malformed completed prefix can become accepted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ScanCursor ScanCursorResult
 ScanCursorLineForward ScanFastLine ScanFastLineLocal ScanFastNewline ScanLineConsumed
 ScanLineExtension ExportFastDriver ExportByteLines.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportFastFeedPrefix.
Lemma advance:forall st input number record rest leftover,
 Scan.naiveLine input=ok(record,Some rest)leftover->forall extra,
 ExportByteLines.parseLines st(input++extra)number=
 match ExportFastDriver.applyRecord st(S number)record with
 |inl reason=>inl reason|inr next=>ExportByteLines.parseLines next(rest++extra)(S number)end.
Proof.
 intros st input number record rest leftover scanned extra.
 rewrite ExportByteLines.source,(ScanLineExtension.complete input record rest leftover scanned extra).
 destruct(ScanLineConsumed.complete_prefix input record rest leftover scanned)as[pre[E[none tail]]].
 assert(progress:(length(rest++extra)<?length(input++extra))=true).
 {apply Nat.ltb_lt;rewrite E,!length_app;cbn[length];lia. }
 destruct(ExportFastDriver.applyRecord st(S number)record);[reflexivity|rewrite progress;reflexivity].
Qed.
Definition Behavior(width:nat)(st:StateD)(b:Bytes)(i number:nat)(r:ExportLocated.Result(StateD*nat*nat)):Prop:=
 match r with
 |inl reason=>forall extra out,ExportByteLines.parseLines st(skipn i b++extra)number<>inr out
 |inr((next,lineNo),j)=>i<=j/\j<=length b/\~In 10(skipn j b)/\
   forall extra out,(ExportByteLines.parseLines st(skipn i b++extra)number=inr out<->
     ExportByteLines.parseLines next(skipn j b++extra)lineNo=inr out)end.
Theorem checked:forall width b i st number,length b<width->Forall(fun c=>c<256)b->i<=length b->
 Behavior width st b i number(ExportFastDriver.feedChunk width st b i number).
Proof.
 assert(bounded:forall measure width b i st number,length b-i<measure->
 length b<width->Forall(fun c=>c<256)b->i<=length b->
 Behavior width st b i number(ExportFastDriver.feedChunk width st b i number)).
 {intro measure;induction measure as[|measure ih];intros width b i st number enough size bytes cursor;[lia|].
  rewrite ExportFastDriver.feed_source;destruct(i<?length b)eqn:inside.
  - pose proof(ScanFastLine.refines width b i size bytes)as reading.
    destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position]eqn:scanned.
    + destruct j as[|j].
      * cbn[Nat.eqb Behavior];split;[lia|split;[exact cursor|split;[eapply ScanFastLineLocal.incomplete;eauto|intros;reflexivity]]].
      * cbn[Nat.eqb];destruct(ScanFastLineLocal.complete width b i record(S j)size bytes scanned ltac:(discriminate))as[pre[input[none[at_end[progress end_bound]]]]].
        cbn[ScanCursorLineForward.eraseLine]in reading.
        assert(advance_test:(i<?S j)=true)by(apply Nat.ltb_lt;assumption).
        pose proof(advance st(skipn i b)number record(skipn(S j)b)(skipn(S j)b)(eq_sym reading))as step.
        destruct(ExportFastDriver.applyRecord st(S number)record)as[reason|next]eqn:applied.
        -- cbn[Behavior];intros extra out accepted;rewrite step in accepted;discriminate.
        -- rewrite advance_test;pose proof(ih width b(S j)next(S number)ltac:(lia)size bytes end_bound)as remainder.
           destruct(ExportFastDriver.feedChunk width next b(S j)(S number))as[reason|[[final lineNo]endpoint]]eqn:fed;cbn[Behavior]in remainder|-*.
           ++ intros extra out accepted;rewrite step in accepted;exact(remainder extra out accepted).
           ++ destruct remainder as[lo[hi[no_newline same]]];split;[lia|split;[exact hi|split;[exact no_newline|]]].
              intros extra out;rewrite step;apply same.
    + destruct(ScanFastNewline.newlineFrom width b i)eqn:newline;cbn[Behavior].
      * apply(ScanFastNewline.found width b i size)in newline.
        cbn[ScanCursorLineForward.eraseLine]in reading;intros extra out accepted.
        rewrite ExportByteLines.source,(ScanLineExtension.failed(skipn i b)tag(skipn position b)(eq_sym reading)newline extra)in accepted;discriminate.
      * split;[lia|split;[exact cursor|split]].
        -- intro found;apply(ScanFastNewline.found width b i size)in found;congruence.
        -- intros;reflexivity.
  - apply Nat.ltb_ge in inside;cbn[Behavior];split;[lia|split;[exact cursor|split]].
    + rewrite ScanCursor.suffix_end by assumption;intro found;contradiction.
    + intros;reflexivity. }
 intros;apply(bounded(S(length b-i)));auto;lia.
Qed.
End ExportFastFeedPrefix.
Print Assumptions ExportFastFeedPrefix.checked.
