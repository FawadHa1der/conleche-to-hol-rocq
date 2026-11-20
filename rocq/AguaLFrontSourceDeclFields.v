(** Exact ordered emitted key dispatch, related to source slots. The local
    reader relation is discharged by concrete scanner models, not assumed
    at the checker endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontSourceDeclReadout
 ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceSubEnd.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontSourceDeclReadout
 ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceSubEnd.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclFields.
Fixpoint declFind key fields:=match fields with
 |[]=>None
 |f::rest=>if eqb(W(Z.of_nat(keyCode key)))(W(declKey f))then Some f else declFind key rest end.
Definition DeclFieldsSource {State} m reader fields (source:Key->option(Slot State)):=
 forall key,match declFind key fields,source key with
 |None,None=>True
 |Some f,Some slot=>declBit f=Z.of_nat(mask slot)/\(mask slot<2048)%nat/\
  forall position start state,(position<start<=List.length(frontInput m))%nat->
   DeclReaderSource(declReader f)(reader(declReader f)m(W(Z.of_nat position))(W(Z.of_nat start)))
    position(readerEnd(read slot(frontInput m)start state))/\
   (readerEnd(read slot(frontInput m)start state)<=List.length(frontInput m))%nat
 |_,_=>False end.
Local Opaque word U W eqb.
Theorem decl_fields_selected reader fields s key:
 locals s 5%nat=W(Z.of_nat(keyCode key))->
 declFieldsModel reader fields s=match declFind key fields with
 |None=>(Returned[W 0],s)|Some f=>declFieldModel reader f s end.
Proof.
 intro Key;induction fields as[|f rest IH];[reflexivity|].
 cbn[declFieldsModel declFind];rewrite Key;destruct(eqb(W(Z.of_nat(keyCode key)))(W(declKey f)));auto.
Qed.
End AguaLFrontSourceDeclFields.
Print Assumptions AguaLFrontSourceDeclFields.decl_fields_selected.
