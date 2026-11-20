(** In-flight call identity is preserved by the concrete reference protocol;
    the returned value is derived from the shared cell's current value. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceRefProtocol SourceRefHistory.
Unset Implicit Arguments.
Module SourceRefCalls.
Import SourceRefProtocol SourceRefHistory.
Definition Active op p:=match op with
 |Get=>p=WaitingGet \/ exists v b,p=HeldGet v b
 |ModifyGet f=>p=WaitingModify f \/ exists v,p=HeldModify f v end.
Definition answer op value:=match op with Get=>(value,value)|ModifyGet f=>f value end.
Definition reply op w value:=match op with
 |Get=>Read w value|ModifyGet f=>Modify w value(fst(f value))(snd(f value))end.
Definition response event:=match event with Silent=>None|Read _ value|Modify _ _ value _=>Some value end.
Lemma reply_response op w value:response(reply op w value)=Some(fst(answer op value)).
Proof. destruct op;reflexivity. Qed.
Lemma reply_observe op w value:observe value(reply op w value)=Some(snd(answer op value)).
Proof. destruct op;unfold reply,observe,answer;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma invoke_active s w op out:invoke w op s=Some out->Active op(threads out w).
Proof.
 unfold invoke;destruct(threads s w);try discriminate;intro Equal;inversion Equal;subst out;
 cbn[update threads];rewrite same;destruct op;left;reflexivity.
Qed.
Lemma invoke_frame s w op out j:invoke w op s=Some out->j<>w->threads out j=threads s j.
Proof.
 unfold invoke;destruct(threads s w);try discriminate;intros Equal Different;inversion Equal;subst out;
 cbn[update threads];apply other;exact Different.
Qed.
Lemma tick_frame s w out event j:tick w s=Some(out,event)->j<>w->threads out j=threads s j.
Proof.
 unfold tick;destruct(threads s w)as[| |f|v b|f v|v];try discriminate.
 - destruct(cell s);intros Equal Different;inversion Equal;subst out;[cbn[threads];apply other;exact Different|reflexivity].
 - destruct(cell s);intros Equal Different;inversion Equal;subst out;[cbn[threads];apply other;exact Different|reflexivity].
 - destruct b;intros Equal Different;inversion Equal;subst out;cbn[update threads];apply other;exact Different.
 - intros Equal Different;inversion Equal;subst out;cbn[threads];apply other;exact Different.
Qed.
Lemma classification value s w op out event:Good value s->Active op(threads s w)->tick w s=Some(out,event)->
 (event=Silent /\ Active op(threads out w)) \/
 (event=reply op w value /\ threads out w=Returned(fst(answer op value))).
Proof.
 intros Valid Active Run;destruct op as[|f].
 - destruct Active as[Waiting|[v[b Held]]].
   + unfold tick in Run;rewrite Waiting in Run;destruct(cell s);inversion Run;subst out event;left;split;[reflexivity| |reflexivity|left;exact Waiting].
     cbn[threads];rewrite same;right;exists n,false;reflexivity.
   + assert(Own:owned(threads s w)=Some v)by(rewrite Held;reflexivity).
     destruct(owner value s w v Valid Own)as[_[Equal _]];subst v.
     unfold tick in Run;rewrite Held in Run;destruct b;inversion Run;subst out event.
     * right;split;[reflexivity|cbn[threads];rewrite same;reflexivity].
     * left;split;[reflexivity|cbn[update threads];rewrite same;right;exists value,true;reflexivity].
 - destruct Active as[Waiting|[v Held]].
   + unfold tick in Run;rewrite Waiting in Run;destruct(cell s);inversion Run;subst out event;left;split;[reflexivity| |reflexivity|left;exact Waiting].
     cbn[threads];rewrite same;right;exists n;reflexivity.
   + assert(Own:owned(threads s w)=Some v)by(rewrite Held;reflexivity).
     destruct(owner value s w v Valid Own)as[_[Equal _]];subst v.
     unfold tick in Run;rewrite Held in Run;inversion Run;subst out event.
     right;split;[reflexivity|cbn[threads];rewrite same;reflexivity].
Qed.
Theorem step value s w op out event:Good value s->Active op(threads s w)->tick w s=Some(out,event)->
 (event=Silent /\ Active op(threads out w) /\ Good value out) \/
 (event=reply op w value /\ threads out w=Returned(fst(answer op value)) /\ Good(snd(answer op value))out).
Proof.
 intros Valid Active Run;destruct(classification value s w op out event Valid Active Run)as[[Silent Next]|[Reply Returned]].
 - subst event;left;split;[reflexivity|split;[exact Next|]].
   destruct(refinement value s w out SourceRefProtocol.Silent Valid Run)as[v[Observed GoodOut]].
   inversion Observed;subst v;exact GoodOut.
 - subst event;right;split;[reflexivity|split;[exact Returned|]].
   destruct(refinement value s w out(reply op w value)Valid Run)as[v[Observed GoodOut]].
   rewrite reply_observe in Observed;inversion Observed;subst v;exact GoodOut.
Qed.
Theorem available s w op:Active op(threads s w)->exists out event,tick w s=Some(out,event).
Proof.
 destruct op as[|f];intros[Waiting|Held];unfold tick;try rewrite Waiting.
 - destruct(cell s);eexists;eexists;reflexivity.
 - destruct Held as[v[b Held]];rewrite Held;destruct b;eexists;eexists;reflexivity.
 - destruct(cell s);eexists;eexists;reflexivity.
 - destruct Held as[v Held];rewrite Held;eexists;eexists;reflexivity.
Qed.
End SourceRefCalls.
Print Assumptions SourceRefCalls.step.
Print Assumptions SourceRefCalls.available.
