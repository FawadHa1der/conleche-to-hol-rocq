(** Pointwise source Twin, without a functional extensionality axiom.
    Equal reads and counters are preserved by actual constant/table pushes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceIndexDelta
 SourceDeferredView SourceWorkerView.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexTwin.
Record Twin(a b:SourceIndex.Indexed):Prop:=mkTwin{
 find:forall n,SourceIndex.find a n=SourceIndex.find b n;
 raw:forall n,SourceIndex.rawTable a n=SourceIndex.rawTable b n;
 visible:SourceIndex.visibleBelow a=SourceIndex.visibleBelow b;
 below_left:SourceIndexBelow.Below a;below_right:SourceIndexBelow.Below b}.
Theorem table a b:Twin a b->forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Proof. intros H n;unfold SourceIndex.findTable;rewrite(find _ _ H n),(raw _ _ H n);reflexivity. Qed.
Theorem push a b ci:Twin a b->Twin(SourceIndex.push a ci)(SourceIndex.push b ci).
Proof.
 intros[Find Raw Visible Left Right];constructor.
 - intro n;rewrite(SourceIndexBelow.find_push a ci Left n),(SourceIndexBelow.find_push b ci Right n),Find;reflexivity.
 - exact Raw.
 - cbn[SourceIndex.push SourceIndex.visibleBelow];rewrite Visible;reflexivity.
 - apply SourceIndexBelow.push;exact Left.
 - apply SourceIndexBelow.push;exact Right.
Qed.
Theorem push_table a b t:Twin a b->Twin(SourceIndex.pushTable a t)(SourceIndex.pushTable b t).
Proof.
 intros[Find Raw Visible Left Right];constructor.
 - exact Find.
 - intro n;change((if Name_eqb(pt_structName t)n then Some t else SourceIndex.rawTable a n)=
   (if Name_eqb(pt_structName t)n then Some t else SourceIndex.rawTable b n));rewrite Raw;reflexivity.
 - exact Visible.
 - apply SourceIndexBelow.table;exact Left.
 - apply SourceIndexBelow.table;exact Right.
Qed.
Theorem all L:forall a b,Twin a b->Twin(SourceIndexDelta.pushAll L a)(SourceIndexDelta.pushAll L b).
Proof. induction L as[|ci L IH];intros a b H;[exact H|apply IH,push;exact H]. Qed.
Theorem tables Q:forall a b,Twin a b->Twin(SourceIndex.pushTables Q a)(SourceIndex.pushTables Q b).
Proof. induction Q as[|t Q IH];intros a b H;[exact H|apply IH,push_table;exact H]. Qed.
Theorem delta L Q a b:Twin a b->Twin(SourceIndexDelta.pushDelta L Q a)(SourceIndexDelta.pushDelta L Q b).
Proof. intro H;apply tables,all;exact H. Qed.
Theorem worker hash B slots fe:SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->
 Twin(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))fe.
Proof.
 intros Below Agree;destruct(SourceWorkerView.agrees hash B slots fe Agree)as[Find[Raw Table]].
 constructor;try assumption;[reflexivity|apply SourceWorkerView.below].
Qed.
End SourceIndexTwin.
Print Assumptions SourceIndexTwin.delta.
Print Assumptions SourceIndexTwin.worker.
