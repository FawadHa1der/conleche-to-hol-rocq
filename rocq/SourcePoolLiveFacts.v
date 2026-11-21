(** Every reported value is derived from actual sequential cell reads, even
    when other workers update their cells between those reads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourcePoolLive ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolLiveFacts.
Import SourcePoolLive.
Lemma read_summary now live cursor next event reading:read now live cursor=Some(next,event,reading)->
 seen next=fold_left observe(observed reading)(seen cursor).
Proof.
 unfold read;destruct(pending cursor)as[c|].
 - intro Run;inversion Run;reflexivity.
 - destruct(nth_error(current live)(index cursor))as[c|];[|discriminate].
   destruct(0<?c);intro Run;inversion Run;reflexivity.
Qed.
Lemma step_summary now action live cursor mid next event reading:
 step now action live cursor=Some(mid,next,event,reading)->
 seen next=fold_left observe(observed reading)(seen cursor).
Proof.
 destruct action;cbn[step];intro Run;try solve[inversion Run;reflexivity].
 destruct(read now live cursor)as[[[value e]r]|]eqn:Read;[|discriminate].
 inversion Run;subst;exact(read_summary _ _ _ _ _ _ Read).
Qed.
Theorem run_summary now live cursor events readings out final:Runs now live cursor events readings out final->
 seen final=fold_left observe readings(seen cursor).
Proof.
 intro Run;induction Run;[reflexivity|rewrite IHRun,fold_left_app;rewrite <-(step_summary _ _ _ _ _ _ _ _ H);reflexivity].
Qed.
Theorem rendered now workers label live events readings out final:
 Runs now live reader events readings out final->render now workers label(seen final)=render now workers label(summary readings).
Proof. intro Run;rewrite(run_summary _ _ _ _ _ _ _ Run);reflexivity. Qed.
Lemma step_size now action live cursor mid next event reading:
 step now action live cursor=Some(mid,next,event,reading)->
 length(current mid)=length(current live) /\ length(starts mid)=length(starts live).
Proof.
 destruct action;cbn[step];intro Run.
 - destruct(read now live cursor)as[[[value e]r]|];inversion Run;split;reflexivity.
 - inversion Run;split;[reflexivity|apply ExportRoundsSet.size].
 - inversion Run;split;[apply ExportRoundsSet.size|reflexivity].
 - inversion Run;split;[apply ExportRoundsSet.size|reflexivity].
Qed.
Theorem run_size now live cursor events readings out final:Runs now live cursor events readings out final->
 length(current out)=length(current live) /\ length(starts out)=length(starts live).
Proof.
 intro Run;induction Run;[split;reflexivity|].
 destruct IHRun as[Cur Starts];destruct(step_size _ _ _ _ _ _ _ _ H)as[CurStep StartStep];split;congruence.
Qed.
Definition Valid live cursor:=index cursor<=length(current live) /\
 forall c,pending cursor=Some c->0<c /\ index cursor<length(current live).
Theorem initial live:Valid live reader.
Proof. split;[cbn[reader index];lia|intros c Impossible;discriminate]. Qed.
Theorem read_valid now live cursor next event reading:Valid live cursor->
 read now live cursor=Some(next,event,reading)->Valid live next.
Proof.
 intros[Bound Active]Run;unfold read in Run;destruct(pending cursor)as[c|]eqn:Pending.
 - destruct(Active c eq_refl)as[Positive Inside];inversion Run;subst next.
   split;[cbn[index];lia|intros v Impossible;discriminate].
 - destruct(nth_error(current live)(index cursor))as[c|]eqn:At;[|discriminate].
   assert(Inside:index cursor<length(current live))by(apply nth_error_Some;rewrite At;discriminate).
   destruct(0<?c)eqn:Positive;inversion Run;subst next.
   + split;[exact Bound|intros v Equal;inversion Equal;subst v;split;[apply Nat.ltb_lt;exact Positive|exact Inside]].
   + split;[cbn[index];lia|intros v Impossible;discriminate].
Qed.
Theorem step_valid now action live cursor mid next event reading:Valid live cursor->
 step now action live cursor=Some(mid,next,event,reading)->Valid mid next.
Proof.
 intros Good Run;destruct action;cbn[step]in Run.
 - destruct(read now live cursor)as[[[value e]r]|]eqn:Read;[|discriminate].
   inversion Run;subst;exact(read_valid _ _ _ _ _ _ Good Read).
 - inversion Run;subst;exact Good.
 - inversion Run;subst;unfold Valid;cbn[active idle current];rewrite ExportRoundsSet.size;exact Good.
 - inversion Run;subst;unfold Valid;cbn[active idle current];rewrite ExportRoundsSet.size;exact Good.
Qed.
Theorem run_valid now live cursor events readings out final:Runs now live cursor events readings out final->
 Valid live cursor->Valid out final.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply step_valid;[exact Good|exact H]]. Qed.
Theorem read_none now live cursor:read now live cursor=None<->finished live cursor=true.
Proof.
 unfold read,finished;destruct(pending cursor)as[c|];[split;discriminate|].
 destruct(nth_error(current live)(index cursor))as[c|]eqn:At.
 - assert(Inside:index cursor<length(current live))by(apply nth_error_Some;rewrite At;discriminate).
   destruct(0<?c);split;intro H;try discriminate;apply Nat.leb_le in H;lia.
 - apply nth_error_None in At;split;[intro;apply Nat.leb_le;exact At|intro;reflexivity].
Qed.
End SourcePoolLiveFacts.
Print Assumptions SourcePoolLiveFacts.rendered.
Print Assumptions SourcePoolLiveFacts.run_valid.
Print Assumptions SourcePoolLiveFacts.read_none.
