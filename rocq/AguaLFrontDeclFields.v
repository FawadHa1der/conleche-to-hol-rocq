(** Ordered field dispatch and duplicate rejection for the exact declaration
    templates. Reader calls are composed at their actual state and arguments. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclFields.
Definition DeclReads p call fields read s:=forall f,In f fields->
 invoke p call(declReaderName(declReader f))
 (declReadInputs(declReader f)(locals s 4%nat)(locals s 6%nat))s=
 Ok(declReadValues(declReader f)(read(declReader f)(heap s)(locals s 4%nat)(locals s 6%nat)),s).
Definition declFieldModel read f s:=
 if negb(eqb(evalBin BAnd(locals s 2%nat)(W(declBit f)))(W 0))then(Returned[W 0],s)else
 declReadModel(declReader f)(declBit f)(read(declReader f)(heap s)(locals s 4%nat)(locals s 6%nat))s.
Fixpoint declFieldsModel read fields s:=match fields with
 |[] =>(Returned[W 0],s)
 |f::rest=>if eqb(locals s 5%nat)(W(declKey f))then declFieldModel read f s else declFieldsModel read rest s end.
Local Opaque word byte U W B UB add eqb evalBin.
Theorem decl_field p call read f s:
 DeclReads p call[f]read s->step p call(declField f)s=Ok(declFieldModel read f s).
Proof.
 intro Reads;unfold declField,declFieldModel;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(evalBin BAnd(locals s 2%nat)(W(declBit f)))(W 0)));cbn[bind].
 - rewrite decl_fail;reflexivity.
 - apply decl_read;apply Reads;now left.
Qed.
Theorem decl_fields p call read fields s:
 DeclReads p call fields read s->step p call(declFields fields)s=Ok(declFieldsModel read fields s).
Proof.
 induction fields as[|f rest IH];intro Reads;[apply decl_fail|].
 cbn[declFields declFieldsModel step evalC evalE evalCmp bind].
 destruct(eqb(locals s 5%nat)(W(declKey f)));cbn[bind].
 - apply decl_field;intros g Member;apply Reads;destruct Member as[<-|[]];now left.
 - apply IH;intros g Member;apply Reads;now right.
Qed.
Lemma decl_read_heap r bit v s:heap(snd(declReadModel r bit v s))=heap s.
Proof.
 unfold declReadModel,declReadState;destruct r;
 cbn[declReaderSlots declReadValues setLocs setLoc heap declReadRejected declReaderProgress].
 all:repeat match goal with|-context[if ?test then _ else _]=>destruct test end;reflexivity.
Qed.
Lemma decl_fields_heap read fields s:heap(snd(declFieldsModel read fields s))=heap s.
Proof.
 induction fields as[|f rest IH];[reflexivity|];cbn[declFieldsModel].
 destruct(eqb(locals s 5%nat)(W(declKey f)));[|exact IH].
 unfold declFieldModel;destruct(negb(eqb(evalBin BAnd(locals s 2%nat)(W(declBit f)))(W 0)));
 [reflexivity|apply decl_read_heap].
Qed.
Lemma decl_read_signal r bit v s:fst(declReadModel r bit v s)<>Broke.
Proof.
 unfold declReadModel;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;discriminate.
Qed.
Lemma decl_fields_signal read fields s:fst(declFieldsModel read fields s)<>Broke.
Proof.
 induction fields as[|f rest IH];[discriminate|];cbn[declFieldsModel].
 destruct(eqb(locals s 5%nat)(W(declKey f)));[|exact IH].
 unfold declFieldModel;destruct(negb(eqb(evalBin BAnd(locals s 2%nat)(W(declBit f)))(W 0)));
 [discriminate|apply decl_read_signal].
Qed.
End AguaLFrontDeclFields.
Print Assumptions AguaLFrontDeclFields.decl_fields.
