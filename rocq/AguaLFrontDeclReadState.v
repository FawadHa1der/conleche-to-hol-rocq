(** Exact acceptance bit and live state fields of a declaration reader.
    Discarded payload registers do not affect subsequent validator control. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclReadState.
Definition declReadSuccess r v position:=negb(declReadRejected r v)&&
 negb(declReaderProgress r&&(U(readEnd v)<=?U position)).
Local Opaque word U W evalBin.
Lemma decl_read_outcome r bit v s:
 fst(declReadModel r bit v s)=if declReadSuccess r v(locals s 4%nat)then Normal else Returned[W 0].
Proof.
 unfold declReadModel,declReadSuccess;destruct(declReadRejected r v),
 (declReaderProgress r&&(U(readEnd v)<=?U(locals s 4%nat)));reflexivity.
Qed.
Theorem decl_read_frame r bit v s last:
 declReadModel r bit v s=(Normal,last)->
 heap last=heap s /\locals last 0%nat=locals s 0%nat /\locals last 1%nat=locals s 1%nat /\
 locals last 2%nat=evalBin BOr(locals s 2%nat)(W bit) /\locals last 7%nat=readEnd v.
Proof.
 unfold declReadModel;destruct(declReadRejected r v),
 (declReaderProgress r&&(U(readEnd v)<=?U(locals s 4%nat)));intro Model;try discriminate.
 inversion Model;subst last;destruct r;repeat split;reflexivity.
Qed.
End AguaLFrontDeclReadState.
Print Assumptions AguaLFrontDeclReadState.decl_read_frame.
