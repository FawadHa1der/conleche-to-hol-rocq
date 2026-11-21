(** Worker-local statistics may be computed while a heartbeat is pending,
    but are committed only after its successful cleanup. This companion
    state records the exact add operation and discards failed task payloads.
    The connection to monitored transitions is proved separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceStats SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolStatsDelay.
Module S:=SourceStats.
Definition Text:=SourceIOEffects.Text.
Inductive Phase:=Clean|Owed(k ts te:nat)|Aborted(error:Text)(k ts te:nat).
Record State:=mkState{early:S.WStats;committed:S.WStats;phase:Phase}.
Definition initial:=mkState S.empty S.empty Clean.
Definition Good s:=early s=match phase s with Clean=>committed s|Owed k ts te|Aborted _ k ts te=>S.add(committed s)k ts te end.
Inductive Action:=Account(k ts te:nat)|Complete|Fail(error:Text)|Immediate(k ts te:nat).
Definition step action s:option State:=match action,phase s with
 |Account k ts te,Clean=>Some(mkState(S.add(early s)k ts te)(committed s)(Owed k ts te))
 |Complete,Owed k ts te=>Some(mkState(early s)(S.add(committed s)k ts te)Clean)
 |Fail error,Owed k ts te=>Some(mkState(early s)(committed s)(Aborted error k ts te))
 |Immediate k ts te,Clean=>Some(mkState(S.add(early s)k ts te)(S.add(committed s)k ts te)Clean)
 |_,_=>None end.
Theorem initial_good:Good initial.
Proof. reflexivity. Qed.
Theorem step_good action s out:Good s->step action s=Some out->Good out.
Proof.
 unfold Good,step;destruct action;destruct(phase s);intros GoodS Run;inversion Run;subst;cbn[early committed phase];congruence.
Qed.
Definition receipt s:option(Text+S.WStats):=match phase s with
 |Clean=>Some(inr(committed s))|Owed _ _ _=>None|Aborted error _ _ _=>Some(inl error)end.
Definition shadow_receipt s:option(Text+S.WStats):=match phase s with
 |Clean=>Some(inr(early s))|Owed _ _ _=>None|Aborted error _ _ _=>Some(inl error)end.
Theorem receipt_exact s:Good s->receipt s=shadow_receipt s.
Proof. unfold Good,receipt,shadow_receipt;destruct(phase s);intro Equal;congruence. Qed.
Theorem pending_private s k ts te:phase s=Owed k ts te->receipt s=None.
Proof. intro Pending;unfold receipt;rewrite Pending;reflexivity. Qed.
Theorem failure_discards s error k ts te:phase s=Aborted error k ts te->receipt s=Some(inl error).
Proof. intro Failed;unfold receipt;rewrite Failed;reflexivity. Qed.
End SourcePoolStatsDelay.
Print Assumptions SourcePoolStatsDelay.step_good.
Print Assumptions SourcePoolStatsDelay.receipt_exact.
