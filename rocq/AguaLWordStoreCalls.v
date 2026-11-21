(** A source-checkable word-store footprint is sound for recursive calls
    and loops, with no supplied memory-frame oracle. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly AguaLWordStoreFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly AguaLWordStoreFrame.
Unset Implicit Arguments.
Module AguaLWordStoreCalls.
Theorem word_store_step allowed calls p k:WordStoreClosed allowed calls p->
 (forall c s r final,wordStoreSafeb allowed calls c=true->k c s=Ok(r,final)->WordStoreFrame allowed(heap s)(heap final))->
 forall c s r final,wordStoreSafeb allowed calls c=true->step p k c s=Ok(r,final)->WordStoreFrame allowed(heap s)(heap final).
Proof.
 intros Closed K c;induction c;intros initial r final Safe Run;cbn[wordStoreSafeb]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst;apply word_store_refl.
 - read_eval Run;injection Run as Signal State;subst;apply word_store_refl.
 - read_eval Run;match type of Run with context[bound ?index(words(heap initial)?array)]=>destruct(bound index(words(heap initial)array))end;[|discriminate].
   injection Run as Signal State;subst;apply word_store_write.
   apply existsb_exists in Safe as[b[Member Equal]];apply Nat.eqb_eq in Equal;subst b;exact Member.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p k c1 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   pose proof(IHc1 initial signal mid A First)as Frame;destruct signal.
   + eapply word_store_trans;[exact Frame|eapply IHc2;[exact B|exact Run]].
   + injection Run as Signal State;subst;exact Frame.
   + injection Run as Signal State;subst;exact Frame.
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHc1|eapply IHc2];eassumption.
 - read_eval Run;destruct b.
   + destruct(step p k c0 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
     pose proof(IHc initial signal mid Safe First)as Frame;destruct signal.
     * eapply word_store_trans;[exact Frame|exact(K(While c c0)mid r final Safe Run)].
     * injection Run as Signal State;subst;exact Frame.
     * injection Run as Signal State;subst;exact Frame.
   + injection Run as Signal State;subst;apply word_store_refl.
 - injection Run as Signal State;subst;apply word_store_refl.
 - read_eval Run;injection Run as Signal State;subst;apply word_store_refl.
 - read_eval Run;unfold invoke in Run.
   destruct(lookup p s)as[fd|]eqn:Lookup;cbn[bind]in Run;[|discriminate].
   destruct(k(body fd)(State(heap initial)(localsInit l1)))as[[signal mid]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   injection Run as Signal State;subst;rewrite setLocs_heap.
   exact(K(body fd)(State(heap initial)(localsInit l1))signal mid(Closed s fd Safe Lookup)Body).
 - read_eval Run;discriminate.
 - read_eval Run.
   destruct((U w<=?U w0)%Z&&(U w0<=?Z.of_nat(List.length(src8(heap initial)b)))%Z);[|discriminate].
   injection Run as Signal State;subst;apply word_store_refl.
Qed.
Theorem word_store_exec allowed calls p:WordStoreClosed allowed calls p->forall fuel c s r final,
 wordStoreSafeb allowed calls c=true->exec p fuel c s=Ok(r,final)->WordStoreFrame allowed(heap s)(heap final).
Proof.
 intros Closed fuel;induction fuel as[|fuel IH];intros c s r final Safe Run;[discriminate|].
 eapply word_store_step;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem word_store_call allowed calls p fuel name args s values final:
 WordStoreClosed allowed calls p->calls name=true->invoke p(exec p fuel)name args s=Ok(values,final)->WordStoreFrame allowed(heap s)(heap final).
Proof.
 intros Closed Allowed Run;unfold invoke in Run;destruct(lookup p name)as[fd|]eqn:Lookup;cbn[bind]in Run;[|discriminate].
 destruct(exec p fuel(body fd)(State(heap s)(localsInit args)))as[[signal mid]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Values Final;subst final.
 exact(word_store_exec allowed calls p Closed fuel(body fd)(State(heap s)(localsInit args))signal mid(Closed name fd Allowed Lookup)Body).
Qed.
End AguaLWordStoreCalls.
Print Assumptions AguaLWordStoreCalls.word_store_call.
