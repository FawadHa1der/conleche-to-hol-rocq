(** Compose the real escape-decoder and UTF-8 calls after a plain run.
    Helper contracts are independently proved and specialized to the literal
    program; the loop still executes ordinary source Call statements. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeModel AguaLFrontUtf8Model
  AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeShape.
Import ListNotations X64Words AguaL AguaLFrontEscapeModel AguaLFrontUtf8Model
  AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeShape.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeTail.
Definition escapeTailCode escapeName utf8Name :=
  Ite (Compare Ult (Var 4) (Var 1))
    (Seq (Call [6%nat;7%nat;8%nat] escapeName [Var 4;Var 1])
    (Seq (Ite (Compare Eq (Var 6) (Const(W 0))) (Stop(Const(W 0))) Skip)
    (Seq (Call [3%nat] utf8Name [Var 2;Var 3;Var 7])
    (Seq (Ite (Compare Ule (Var 8) (Var 4)) (Stop(Const(W 0))) Skip) (Assign 4 (Var 8)))))) Skip.
Theorem escape_loop_code_parts classes escapeName utf8Name :
  escapeLoopCode classes escapeName utf8Name=While (Compare Ult (Var 4) (Var 1))
    (Seq (escapeRunCode classes) (escapeTailCode escapeName utf8Name)).
Proof. reflexivity. Qed.
Definition EscapeReadContract p name := forall fuel state index ending values final,
  invoke p (exec p fuel) name [index;ending] state=Ok(values,final) ->
  values=escapeOneModel (heap state) ending index /\ final=state.
Definition EscapeWriteContract p name := forall fuel state top count cp values final,
  invoke p (exec p fuel) name [top;count;cp] state=Ok(values,final) ->
  locals final=locals state /\ exists advanced,values=[advanced] /\
    utf8PutModel (heap state) top count cp=Some(advanced,heap final).
Definition EscapeCursorState cursor s := heap s=escapeMemory cursor /\
  locals s 4=escapeIndex cursor /\ locals s 3=escapeCount cursor.
Definition EscapeLocalsFrame before after := forall n,
  n<>3%nat -> n<>4%nat -> n<>6%nat -> n<>7%nat -> n<>8%nat -> locals after n=locals before n.
Local Opaque word byte U W eqb escapeOneModel utf8PutModel.
Ltac tail_reduce Run := cbn [step evalC evalE evalArgs evalCmp bind setLocs setLoc hd tl locals heap Nat.eqb] in Run.
Theorem escape_tail_body p fuel escapeName utf8Name s signal final :
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  step p (exec p fuel) (escapeTailCode escapeName utf8Name) s=Ok(signal,final) ->
  signal=Normal /\ exists cursor,
    escapeTailModel (heap s) (locals s 2) (locals s 1) (locals s 4) (locals s 3)=Some cursor /\
    EscapeCursorState cursor final /\ EscapeLocalsFrame s final.
Proof.
  intros Read Write Run;unfold escapeTailCode in Run;tail_reduce Run.
  unfold escapeTailModel;destruct(U(locals s 4) <? U(locals s 1)) eqn:Go;cbn [bind] in Run.
  - destruct(invoke p (exec p fuel) escapeName [locals s 4;locals s 1] s) as [[values middle]|error] eqn:Decoded;
      cbn [bind] in Run;[|discriminate].
    destruct(Read fuel s (locals s 4) (locals s 1) values middle Decoded) as [Values Same];subst values middle.
    destruct(escape_one_shape (heap s) (locals s 1) (locals s 4)) as [ok [cp [next Shape]]].
    rewrite Shape in Run|-*;tail_reduce Run.
    destruct(eqb ok (W 0)) eqn:Valid;cbn [bind] in Run;[discriminate|].
    tail_reduce Run.
    set (ready:=setLoc (setLoc (setLoc s 6 ok) 7 cp) 8 next) in *.
    destruct(invoke p (exec p fuel) utf8Name [locals s 2;locals s 3;cp] ready) as [[values written]|error] eqn:Encoded;
      cbn [bind] in Run;[|discriminate].
    destruct(Write fuel ready (locals s 2) (locals s 3) cp values written Encoded)
      as [Locals [advanced [Values Model]]];subst values.
    tail_reduce Run;rewrite Locals in Run;cbn [ready setLoc locals Nat.eqb] in Run.
    destruct(U next <=? U(locals s 4)) eqn:Progress;cbn [bind] in Run;[discriminate|].
    injection Run as Signal Output;subst signal final;split;[reflexivity|].
    exists(EscapeCursor next advanced (heap written));split.
    + change(utf8PutModel (heap s) (locals s 2) (locals s 3) cp=Some(advanced,heap written)) in Model.
      rewrite Model;cbn;try rewrite Progress;reflexivity.
    + split.
      * unfold EscapeCursorState;cbn [escapeMemory escapeIndex escapeCount setLoc heap locals Nat.eqb].
        rewrite Locals;cbn [ready setLoc locals Nat.eqb];split;[reflexivity|split;reflexivity].
      * intros n N3 N4 N6 N7 N8;cbn [setLoc locals].
        rewrite(proj2(Nat.eqb_neq n 4) N4),(proj2(Nat.eqb_neq n 3) N3),Locals.
        cbn [ready setLoc locals];rewrite(proj2(Nat.eqb_neq n 8) N8),
          (proj2(Nat.eqb_neq n 7) N7),(proj2(Nat.eqb_neq n 6) N6);reflexivity.
  - injection Run as Signal Output;subst signal final;split;[reflexivity|].
    exists(EscapeCursor (locals s 4) (locals s 3) (heap s));split;[reflexivity|].
    split;[unfold EscapeCursorState;repeat split;reflexivity|intros n A B C D E;reflexivity].
Qed.
Print Assumptions escape_tail_body.
End AguaLFrontEscapeTail.
