(** Every actual pool call maintains its operation identity and reference
    ownership invariant, including waits, releases and subsequent reuse. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceFrames
 SourceRefProtocol SourceRefHistory SourceRefCalls CachedPoolInterleaving CachedPoolOne.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceValid.
Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceFrames.
Theorem tick_valid mode fe pcs s w out:Good s->tick mode fe pcs w s=Some out->Good out.
Proof.
 intros Valid Run;pose proof Valid as[Next[Limit All]];unfold tick in Run.
 destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 pose proof(All w t At)as Local;destruct t as[fuel stage history result].
 cbn[control remaining claims rows]in Run.
 unfold Linked,NextCall,LimitCall,ControlOk in Local;cbn[control remaining]in Local.
 destruct stage as[p| |k|k observed r];destruct Local as[NC[LC Flag]].
 - destruct p as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
   + inversion Run;subst out;apply pure_good;[exact Valid|split;[exact NC|split;[exact LC|exact I]]].
   + destruct(H.invoke w H.claim(nextRef s))as[ref|]eqn:Call;[|discriminate];inversion Run;subst out.
     eapply invoke_next;[exact Valid|exact Call|].
     split;[exact(C.invoke_active _ _ _ _ Call)|split;[exact LC|apply Nat.lt_0_succ]].
   + destruct(H.invoke w H.Get(limitRef s))as[ref|]eqn:Call;[|discriminate];inversion Run;subst out.
     eapply invoke_limit;[exact Valid|exact Call|].
     split;[exact NC|split;[exact(C.invoke_active _ _ _ _ Call)|exact I]].
   + destruct(nth_error pcs k);[|discriminate];destruct(k<?observed);inversion Run;subst out;
     apply pure_good;[exact Valid|split;[exact NC|split;[exact LC|exact I]]|
      exact Valid|split;[exact NC|split;[exact LC|exact I]]].
   + destruct(P.bad nat r)eqn:Bad.
     * destruct(H.invoke w(H.lower k)(limitRef s))as[ref|]eqn:Call;[|discriminate];inversion Run;subst out.
       eapply invoke_limit;[exact Valid|exact Call|].
       split;[exact NC|split;[exact(C.invoke_active _ _ _ _ Call)|exact Bad]].
     * inversion Run;subst out;apply pure_good;[exact Valid|split;[exact NC|split;[exact LC|exact I]]].
   + inversion Run;subst out;apply pure_good;[exact Valid|split;[exact NC|split;[exact LC|exact I]]].
 - destruct(R.tick w(nextRef s))as[[ref event]|]eqn:Call;[|discriminate].
   destruct(C.step(cursorShadow s)(nextRef s)w H.claim ref event Next NC Call)as
     [[Silent[Active RefGood]]|[Reply[Returned RefGood]]].
   + subst event;cbn[C.response]in Run;inversion Run;subst out.
     eapply silent_next;[exact Valid|exact Call|exact RefGood|exact At|].
     split;[exact Active|split;[exact LC|exact Flag]].
   + cbn[C.reply H.claim fst snd]in Reply;subst event;cbn[C.response fst snd]in Run.
     destruct(nth_error pcs(cursorShadow s));inversion Run;subst out;
     eapply advance_next;[exact Valid|exact Call|exact RefGood| |exact Valid|exact Call|exact RefGood|];
     split;[right;exists(cursorShadow s);exact Returned|split;[exact LC|exact I]|
      right;exists(cursorShadow s);exact Returned|split;[exact LC|exact I]].
 - destruct(R.tick w(limitRef s))as[[ref event]|]eqn:Call;[|discriminate].
   destruct(C.step(limitShadow s)(limitRef s)w H.Get ref event Limit LC Call)as
     [[Silent[Active RefGood]]|[Reply[Returned RefGood]]].
   + subst event;cbn[C.response]in Run;inversion Run;subst out.
     eapply silent_limit;[exact Valid|exact Call|exact RefGood|exact At|].
     split;[exact NC|split;[exact Active|exact Flag]].
   + cbn[C.reply]in Reply;subst event;cbn[C.response]in Run;inversion Run;subst out.
     eapply advance_limit;[exact Valid|exact Call|exact RefGood|].
     split;[exact NC|split;[right;exists(limitShadow s);exact Returned|exact I]].
 - destruct(R.tick w(limitRef s))as[[ref event]|]eqn:Call;[|discriminate].
   destruct(C.step(limitShadow s)(limitRef s)w(H.lower k)ref event Limit LC Call)as
     [[Silent[Active RefGood]]|[Reply[Returned RefGood]]].
   + subst event;cbn[C.response]in Run;inversion Run;subst out.
     eapply silent_limit;[exact Valid|exact Call|exact RefGood|exact At|].
     split;[exact NC|split;[exact Active|exact Flag]].
   + cbn[C.reply H.lower fst snd]in Reply;subst event;cbn[C.response fst snd]in Run;inversion Run;subst out.
     eapply advance_limit;[exact Valid|exact Call|exact RefGood|].
     split;[exact NC|split;[right;exists 0;exact Returned|exact I]].
Qed.
Theorem runs_valid mode fe pcs s out:Runs mode fe pcs s out->Good s->Good out.
Proof. intro Trace;induction Trace;intro Valid;[exact Valid|apply IHTrace;eapply tick_valid;eauto]. Qed.
End SourceDiagnosticPoolReferenceValid.
Print Assumptions SourceDiagnosticPoolReferenceValid.runs_valid.
