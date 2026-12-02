(** Successful original allocations derive the four fresh slice bounds;
    they preserve the already computed target vector exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLIwAllocFrame AguaLIwAllocStrong
 AguaLAllocationFrame AguaLHoistTargetArray AguaLHoistBucketGeometry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLIwAllocFrame AguaLAllocationFrame AguaLHoistTargetArray.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistApplyAllocate.
Record Reserved before amount base after:Prop:={
 reserved_base:base=frontier before;
 reserved_frontier:U(frontier after)=U base+U amount;
 reserved_small:U base+U amount<wordModulus;
 reserved_room:U base+U amount<=Z.of_nat(List.length(words before(tier0 200)));
 reserved_workspace:words after(tier0 200)=words before(tier0 200);
 reserved_frame:AllocationFrame before after
}.
Local Opaque U W add.
Theorem invocation p fuel name s amount base final:
 lookup p name=Some exactIwAlloc->invoke p(exec p fuel)name[amount]s=Ok([base],final)->
 Reserved(heap s)amount base(heap final)/\locals final=locals s.
Proof.
 intros Lookup Run.
 pose proof(AguaLIwAllocStrong.invocation p fuel name s amount[base]final Lookup Run)as Frame.
 destruct(iw_alloc_execution p fuel name s amount[base]final Lookup Run)as[fresh[Values[Base[Final[Room[Small Header]]]]]].
 injection Values as Equal;subst fresh;split;[constructor|rewrite Final;reflexivity].
 - exact Base.
 - rewrite Final;cbn[heap];unfold frontier;apply iw_alloc_new_frontier;assumption.
 - exact Small.
 - exact Room.
 - rewrite Final;cbn[heap];apply iw_alloc_workspace.
 - exact Frame.
Qed.
Theorem four before h t n final target total heads tails next out targets:
 U target+U total<=U(frontier before)->TargetArray before target targets->
 Reserved before total heads h->Reserved h total tails t->Reserved t total next n->Reserved n total out final->
 AguaLHoistBucketGeometry.Workspace final target heads tails next total/\
 U out=U next+U total/\U out+U total<wordModulus/\
 U out+U total<=Z.of_nat(List.length(words final(tier0 200)))/\
 words final(tier0 200)=words before(tier0 200)/\TargetArray final target targets/\AllocationFrame before final.
Proof.
 intros Ownership Targets H T N O.
 destruct H as[Hbase Hfront Hsmall Hroom Hspace Hframe].
 destruct T as[Tbase Tfront Tsmall Troom Tspace Tframe].
 destruct N as[Nbase Nfront Nsmall Nroom Nspace Nframe].
 destruct O as[Obase Ofront Osmall Oroom Ospace Oframe].
 assert(HT:U tails=U heads+U total)by(rewrite Tbase;exact Hfront).
 assert(TN:U next=U tails+U total)by(rewrite Nbase;exact Tfront).
 assert(NO:U out=U next+U total)by(rewrite Obase;exact Nfront).
 assert(Space:words final(tier0 200)=words before(tier0 200))by(rewrite Ospace,Nspace,Tspace,Hspace;reflexivity).
 assert(OutRoom:U out+U total<=Z.of_nat(List.length(words final(tier0 200))))by(rewrite Ospace;exact Oroom).
 assert(Owned:U target+U total<=U heads)by(rewrite Hbase;exact Ownership).
 split.
 - constructor;pose proof(U_range total);lia.
 - split;[exact NO|split;[exact Osmall|split;[exact OutRoom|split;[exact Space|split]]]].
   + intros position slot Found;unfold readWord;rewrite Space;exact(Targets position slot Found).
   + eapply AguaLAllocationFrame.trans;[exact Hframe|].
     eapply AguaLAllocationFrame.trans;[exact Tframe|].
     eapply AguaLAllocationFrame.trans;[exact Nframe|exact Oframe].
Qed.
End AguaLHoistApplyAllocate.
Print Assumptions AguaLHoistApplyAllocate.four.
