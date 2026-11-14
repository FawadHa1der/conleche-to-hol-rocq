(** Exact append/commutation algebra for source constant/table deltas. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta.
Import ListNotations SourceIndexDelta.
Unset Implicit Arguments.
Module SourceDeltaAlgebra.
Theorem all_append L:forall L' fe,pushAll L'(pushAll L fe)=pushAll(L++L')fe.
Proof. induction L;intros L' fe;cbn[pushAll app];[reflexivity|apply IHL]. Qed.
Theorem tables_append Q:forall Q' fe,SourceIndex.pushTables Q'(SourceIndex.pushTables Q fe)=SourceIndex.pushTables(Q++Q')fe.
Proof. induction Q;intros Q' fe;cbn[SourceIndex.pushTables app];[reflexivity|apply IHQ]. Qed.
Theorem all_table L:forall fe t,pushAll L(SourceIndex.pushTable fe t)=SourceIndex.pushTable(pushAll L fe)t.
Proof. induction L;intros fe t;cbn[pushAll];[reflexivity|rewrite<-IHL;reflexivity]. Qed.
Theorem all_tables Q:forall L fe,pushAll L(SourceIndex.pushTables Q fe)=SourceIndex.pushTables Q(pushAll L fe).
Proof. induction Q;intros L fe;cbn[SourceIndex.pushTables];[reflexivity|rewrite IHQ,all_table;reflexivity]. Qed.
Theorem delta_append L L' Q Q' fe:pushDelta L' Q'(pushDelta L Q fe)=pushDelta(L++L')(Q++Q')fe.
Proof. unfold pushDelta;rewrite all_tables,all_append,tables_append;reflexivity. Qed.
End SourceDeltaAlgebra.
Print Assumptions SourceDeltaAlgebra.delta_append.
