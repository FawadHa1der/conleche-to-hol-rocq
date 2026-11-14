(** Source pushAll/pushDelta values, their counters, and exact last-table
    semantics. These operations commit a worker's result to the serial index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceDeferredBase.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexDelta.
Fixpoint pushAll L fe:=match L with[]=>fe|ci::rest=>pushAll rest(SourceIndex.push fe ci)end.
Definition pushDelta L Q fe:=SourceIndex.pushTables Q(pushAll L fe).
Theorem below L:forall fe,SourceIndexBelow.Below fe->SourceIndexBelow.Below(pushAll L fe).
Proof. induction L;intros fe H;[exact H|apply IHL;apply SourceIndexBelow.push;exact H]. Qed.
Theorem counter L:forall fe,SourceIndex.visibleBelow(pushAll L fe)=SourceIndex.visibleBelow fe+length L.
Proof. induction L;intro fe;cbn[pushAll length];[lia|rewrite IHL;cbn[SourceIndex.push SourceIndex.visibleBelow];lia]. Qed.
Theorem raw L:forall fe n,SourceIndex.rawTable(pushAll L fe)n=SourceIndex.rawTable fe n.
Proof. induction L;intros fe n;cbn[pushAll];[reflexivity|rewrite IHL;reflexivity]. Qed.
Theorem tables_counter Q:forall fe,SourceIndex.visibleBelow(SourceIndex.pushTables Q fe)=SourceIndex.visibleBelow fe.
Proof. induction Q;intro fe;cbn[SourceIndex.pushTables];[reflexivity|rewrite IHQ;reflexivity]. Qed.
Theorem tables_find Q:forall fe n,SourceIndex.find(SourceIndex.pushTables Q fe)n=SourceIndex.find fe n.
Proof. induction Q;intros fe n;cbn[SourceIndex.pushTables];[reflexivity|rewrite IHQ;reflexivity]. Qed.
Theorem tables_raw Q:forall fe n,SourceIndex.rawTable(SourceIndex.pushTables Q fe)n=
 match SourceDeferredBase.lastTable n Q with Some t=>Some t|None=>SourceIndex.rawTable fe n end.
Proof.
 induction Q as[|t Q IH];intros fe n;cbn[SourceIndex.pushTables SourceDeferredBase.lastTable];[reflexivity|].
 rewrite IH;destruct(SourceDeferredBase.lastTable n Q);[reflexivity|].
 change((if Name_eqb(pt_structName t)n then Some t else SourceIndex.rawTable fe n)=
 match(if Name_eqb(pt_structName t)n then Some t else None)with Some t=>Some t|None=>SourceIndex.rawTable fe n end).
 destruct(Name_eqb(pt_structName t)n);reflexivity.
Qed.
Theorem delta_counter L Q fe:SourceIndex.visibleBelow(pushDelta L Q fe)=SourceIndex.visibleBelow fe+length L.
Proof. unfold pushDelta;rewrite tables_counter,counter;reflexivity. Qed.
Theorem delta_raw L Q fe n:SourceIndex.rawTable(pushDelta L Q fe)n=
 match SourceDeferredBase.lastTable n Q with Some t=>Some t|None=>SourceIndex.rawTable fe n end.
Proof. unfold pushDelta;rewrite tables_raw,raw;reflexivity. Qed.
Theorem delta_below L Q fe:SourceIndexBelow.Below fe->SourceIndexBelow.Below(pushDelta L Q fe).
Proof. intro Below;apply SourceIndexBelow.tables;apply below;exact Below. Qed.
End SourceIndexDelta.
Print Assumptions SourceIndexDelta.delta_raw.
Print Assumptions SourceIndexDelta.delta_below.
