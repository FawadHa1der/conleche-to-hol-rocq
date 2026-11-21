(** Exact original workspace reset clears both allocation headers before
    parsing a new inductive block; all capacities and prior non-workspace
    data survive the two checked writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue
 AguaLWordStoreFrame AguaLFrontInductiveWorkCode.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue
 AguaLWordStoreFrame AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkReset.
Definition workResetBody:=
 Seq(Ite(COr(Compare Eq(Len64 70)(Const(W 0)))(Compare Eq(Len64 71)(Const(W 0))))(Stop(Const(W 0)))Skip)
 (Seq(St64 70(Const(W 0))(Const(W 0)))(Seq(St64 71(Const(W 0))(Const(W 0)))(Return[Const(W 0)]))).
Definition exactWorkReset:=FunDecl 0 0 workResetBody.
Definition workResetMemory m:=set64(set64 m(tier0 70)(W 0)(W 0))(tier0 71)(W 0)(W 0).
Local Opaque U W word byte bound len64 set64.
Theorem work_reset_success p fuel name s returned final:
 lookup p name=Some exactWorkReset->invoke p(exec p fuel)name[]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\heap final=workResetMemory(heap s)/\
 bound(W 0)(words(heap s)(tier0 70))=true/\bound(W 0)(words(heap s)(tier0 71))=true.
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run;
 cbn[exactWorkReset body exec workResetBody step evalC evalE evalCmp evalArgs bind heap locals setHeap retVal]in Run.
 destruct(eqb(len64(heap s)(tier0 70))(W 0));cbn[bind heap locals]in Run;[discriminate|].
 destruct(eqb(len64(heap s)(tier0 71))(W 0));cbn[bind heap locals]in Run;[discriminate|].
 destruct(bound(W 0)(words(heap s)(tier0 70)))eqn:First;cbn[bind heap locals setHeap retVal]in Run;[|discriminate].
 rewrite words_set64_other in Run by discriminate.
 destruct(bound(W 0)(words(heap s)(tier0 71)))eqn:Second;cbn[bind heap locals setHeap retVal]in Run;[|discriminate].
 injection Run as Returned Final;subst returned final;repeat split;reflexivity.
Qed.
Local Transparent bound.
Theorem work_reset_ready m:
 WorkSmall m 70->WorkSmall m 71->
 bound(W 0)(words m(tier0 70))=true->bound(W 0)(words m(tier0 71))=true->
 WorkReady(workResetMemory m)70/\WorkReady(workResetMemory m)71/\
 readWord(workResetMemory m)(tier0 70)(W 0)=W 0/\readWord(workResetMemory m)(tier0 71)(W 0)=W 0/\
 WordStoreFrame[70;71]%nat m(workResetMemory m).
Proof.
 intros Small70 Small71 Bound70 Bound71.
 assert(Header70:readWord(workResetMemory m)(tier0 70)(W 0)=W 0).
 { unfold workResetMemory;rewrite read_word_set64_other by discriminate;apply read_word_here;exact Bound70. }
 assert(Header71:readWord(workResetMemory m)(tier0 71)(W 0)=W 0).
 { unfold workResetMemory;apply read_word_here;rewrite words_set64_other by discriminate;exact Bound71. }
 assert(Size:forall a,List.length(words(workResetMemory m)a)=List.length(words m a)).
 { intro a;unfold workResetMemory;rewrite !size_set64;reflexivity. }
 unfold bound in Bound70,Bound71;change(U(W 0))with 0 in Bound70,Bound71.
 apply Z.ltb_lt in Bound70;apply Z.ltb_lt in Bound71.
 split;[split|split;[split|split;[exact Header70|split;[exact Header71|]]]].
 - unfold WorkSmall;rewrite Size;exact Small70.
 - rewrite Header70,Size;exact Bound70.
 - unfold WorkSmall;rewrite Size;exact Small71.
 - rewrite Header71,Size;exact Bound71.
 - unfold workResetMemory;eapply word_store_trans;apply word_store_write;cbn;auto.
Qed.
End AguaLFrontInductiveWorkReset.
Print Assumptions AguaLFrontInductiveWorkReset.work_reset_success.
Print Assumptions AguaLFrontInductiveWorkReset.work_reset_ready.
