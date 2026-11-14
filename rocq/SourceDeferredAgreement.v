(** Constructed constant-lookup agreement between the frozen worker view and
    the serial commit index, preserved by each actually checked slot. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceDeferredBase SourceDeferredSlots SourceDeferredCounter.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredAgreement.
Definition Constants hash B slots fe:=forall n,
 SourceDeferredBase.find hash B slots(SourceIndex.visibleBelow fe)n=SourceIndex.find fe n.
Theorem initial hash B slots:Constants hash B slots(SourceIndex.make Env_empty).
Proof. intro n;rewrite SourceDeferredBase.zero_find;reflexivity. Qed.
Theorem push hash B slots fe ci Q:SourceDeferredBase.BaseInj hash B->SourceIndexBelow.Below fe->Constants hash B slots fe->
 SourceDeferredSlots.slotOk hash B slots Q(SourceIndex.visibleBelow fe)ci=true->Constants hash B slots(SourceIndex.push fe ci).
Proof.
 intros Injective Below Agrees Checked n;cbn[SourceIndex.push SourceIndex.visibleBelow].
 rewrite(SourceDeferredCounter.find_step hash B slots(SourceIndex.visibleBelow fe)ci Q Injective Checked n),
   (SourceIndexBelow.find_push fe ci Below n).
 destruct(Name_eqb(ci_name ci)n);[reflexivity|exact(Agrees n)].
Qed.
End SourceDeferredAgreement.
Print Assumptions SourceDeferredAgreement.push.
