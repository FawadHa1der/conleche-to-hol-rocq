(** Finite source-index copies emit the original ordered row handles.
    Existing ordered-write readback theorems then recover every output cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPinVectorWrites AguaLPinVectorRead AguaLPinVectorCompose
 AguaLHoistSourceIndex AguaLHoistBucketGeometry AguaLHoistChainLoop AguaLHoistEmissionFrame AguaLHoistChainSource.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPinVectorWrites AguaLPinVectorRead AguaLPinVectorCompose
 AguaLHoistSourceIndex AguaLHoistChainLoop AguaLHoistEmissionFrame AguaLHoistChainSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistCopyRows.
Definition rows m order entries:=map(fun position=>readWord m(tier0 200)(add order(W(Z.of_nat position))))entries.
Local Opaque U W add readWord set64.
Theorem successor offset:add(W(Z.of_nat offset))(W 1)=W(Z.of_nat(Datatypes.S offset)).
Proof. change(W 1)with(W(Z.of_nat 1));rewrite natural_add,Nat.add_1_r;reflexivity. Qed.
Theorem writes entries m order out offset size:
 Capacity m out size->U order+Z.of_nat size<=U out->Forall(fun position=>(position<size)%nat)entries->
 (offset+List.length entries<=size)%nat->
 Writes out offset(rows m order entries)m(copyRows m order out(W(Z.of_nat offset))entries).
Proof.
 revert m offset;induction entries as[|head rest IH];intros m offset Geometry Separate Bounds Room.
 - constructor.
 - pose proof(Forall_inv Bounds)as Head;pose proof(Forall_inv_tail Bounds)as Tail.
   assert(Inside:(offset<size)%nat)by(cbn[List.length]in Room;lia).
   assert(Size:Z.of_nat size<wordModulus)by(destruct Geometry as[Small Available];pose proof(U_range out);lia).
   assert(Cursor:U(W(Z.of_nat offset))<Z.of_nat size)by(rewrite(index_unsigned size offset Inside Size);lia).
   assert(Bound:bound(address out offset)(words m(tier0 200))=true).
   { unfold bound;apply Z.ltb_lt;rewrite address_unsigned;destruct Geometry as[Small Available];lia. }
   assert(Preserved:rows(set64 m(tier0 200)(address out offset)
    (readWord m(tier0 200)(add order(W(Z.of_nat head)))))order rest=rows m order rest).
   { unfold rows;apply map_ext_in;intros position Member;rewrite address_add.
     apply(input_retained m out size(W(Z.of_nat offset))_ order position Geometry Cursor Separate).
     rewrite Forall_forall in Tail;exact(Tail position Member). }
   cbn[copyRows];unfold chainMemory;rewrite(AguaLHoistBucketGeometry.cell order head),successor,<-(address_add out offset).
   change(Writes out offset(readWord m(tier0 200)(add order(W(Z.of_nat head)))::rows m order rest)m
    (copyRows(set64 m(tier0 200)(address out offset)(readWord m(tier0 200)(add order(W(Z.of_nat head)))))
     order out(W(Z.of_nat(Datatypes.S offset)))rest)).
   apply put;[exact Bound|].
   rewrite <-Preserved;apply IH.
   + apply capacity_write;exact Geometry.
   + exact Separate.
   + exact Tail.
   + cbn[List.length]in Room;lia.
Qed.
Theorem read entries m order out offset size position source:
 Capacity m out size->U order+Z.of_nat size<=U out->Forall(fun node=>(node<size)%nat)entries->
 (offset+List.length entries<=size)%nat->nth_error entries position=Some source->
 readWord(copyRows m order out(W(Z.of_nat offset))entries)(tier0 200)(address out(offset+position))=
 readWord m(tier0 200)(add order(W(Z.of_nat source))).
Proof.
 intros Geometry Separate Bounds Room Found.
 apply(AguaLPinVectorRead.read out offset(rows m order entries)m(copyRows m order out(W(Z.of_nat offset))entries)
  position(readWord m(tier0 200)(add order(W(Z.of_nat source))))).
 - exact(writes entries m order out offset size Geometry Separate Bounds Room).
 - unfold rows;rewrite map_length;destruct Geometry as[Small Available];rewrite Nat2Z.inj_add;lia.
 - unfold rows;rewrite nth_error_map,Found;reflexivity.
Qed.
End AguaLHoistCopyRows.
Print Assumptions AguaLHoistCopyRows.read.
