(** Local exact acceptance and cursor interface for source declaration
    readers. Concrete primitive and nested readers discharge it separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclReadState
 AguaLFrontSourceNatListWords.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclReadState
 AguaLFrontSourceNatListWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclReadout.
Record DeclReaderSource r v position endpoint:Prop:={
 reader_source_accept:declReadSuccess r v(W(Z.of_nat position))=Nat.ltb position endpoint;
 reader_source_end:(position<endpoint)%nat->readEnd v=W(Z.of_nat endpoint)}.
Definition EndpointReader r:=match r with ListReader _|EndReader _=>True|_=>False end.
Local Opaque word U W eqb.
Theorem endpoint_reader_source r v position endpoint:
 EndpointReader r->Z.of_nat position<wordModulus->Z.of_nat endpoint<wordModulus->
 readEnd v=W(Z.of_nat endpoint)->DeclReaderSource r v position endpoint.
Proof.
 intros Kind Position End Output;constructor;[|intros;exact Output].
 unfold declReadSuccess,declReadRejected;destruct r;try contradiction;
 cbn[declReaderProgress];rewrite Output;change(W 0)with(W(Z.of_nat 0));
 rewrite natural_words_eq by(unfold wordModulus in *;lia);
 rewrite !word_constant_value by lia;rewrite natural_leb;
 destruct(Nat.eqb endpoint 0)eqn:Zero;destruct(Nat.leb endpoint position)eqn:Before;
 destruct(Nat.ltb position endpoint)eqn:After;cbn[negb andb];try reflexivity;
 apply Nat.eqb_eq in Zero||apply Nat.eqb_neq in Zero;
 apply Nat.leb_le in Before||apply Nat.leb_gt in Before;
 apply Nat.ltb_lt in After||apply Nat.ltb_ge in After;lia.
Qed.
End AguaLFrontSourceDeclReadout.
Print Assumptions AguaLFrontSourceDeclReadout.endpoint_reader_source.
