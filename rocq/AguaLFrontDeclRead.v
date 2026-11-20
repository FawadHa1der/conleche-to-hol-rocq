(** The four actual declaration reader calling conventions. The contract
    below is local to one invocation, not a declaration-correctness premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclRead.
Record DeclReadout:=Readout{readEnd:word;readFlag:word;readData:word}.
Definition declReadValues r v:=match r with
 |BoolReader _=>[readFlag v;readData v;readEnd v]
 |ListReader _=>[readEnd v;readData v]|_=>[readEnd v]end.
Definition declReadInputs r(position start:word):=match r with SlotReader _=>[position;start]|_=>[start]end.
Definition declReadRejected r v:=eqb(match r with BoolReader _=>readFlag v|_=>readEnd v end)(W 0).
Definition declReadState s r v:=setLocs s(declReaderSlots r)(declReadValues r v).
Definition declReadModel r bit v s:=let ready:=declReadState s r v in
 if declReadRejected r v then(Returned[W 0],ready)else
 if declReaderProgress r && (U(readEnd v)<=?U(locals s 4%nat))then(Returned[W 0],ready)else
 (Normal,setLoc ready 2(evalBin BOr(locals s 2%nat)(W bit))).
Local Opaque word byte U W B UB add eqb evalBin.
Lemma decl_fail p call s:step p call declFail s=Ok(Returned[W 0],s).
Proof. reflexivity. Qed.
Theorem decl_read p call r bit v s:
 invoke p call(declReaderName r)(declReadInputs r(locals s 4%nat)(locals s 6%nat))s=
 Ok(declReadValues r v,s) ->
 step p call(Seq(Call(declReaderSlots r)(declReaderName r)(declReaderArgs r))(declReadTail r bit))s=
 Ok(declReadModel r bit v s).
Proof.
 intro Call;unfold declReadModel,declReadState,declReadRejected;
 destruct r;cbn[declReaderSlots declReaderName declReaderArgs declReadInputs]in Call|-*;
 cbn[step evalArgs evalE bind];rewrite Call;
 cbn[bind declReadValues declReadTail declReaderFlag declReaderProgress setLocs hd tl step evalC evalE evalCmp
  declReadModel declReadState declReaderSlots declReadRejected setLoc locals Nat.eqb];

 repeat match goal with
 | |- context[if ?test then _ else _]=>destruct test eqn:?;
   cbn[bind andb declSet step evalE setLoc locals Nat.eqb];try rewrite decl_fail
 end;reflexivity.
Qed.
End AguaLFrontDeclRead.
Print Assumptions AguaLFrontDeclRead.decl_read.
