(** Exact UTF-8 emitter from pinned Front/Unescape.lean.  The input is
    a machine word; scalar-value validity is a separate decoder obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Code.
Definition utf8Index (i:Z) :=
  Binary BSub (if Z.eqb i 0 then Var 3 else Binary BAdd (Var 3) (Const(W i))) (Var 5).
Definition utf8Tail (shift:Z) := Binary BAdd (Const(W 128))
  (Binary BAnd (if Z.eqb shift 0 then Var 2 else Binary BShr (Var 2) (Const(W shift))) (Const(W 63))).
Definition utf8Lead (prefix shift:Z) := Binary BAdd (Const(W prefix)) (Binary BShr (Var 2) (Const(W shift))).
Definition utf8Byte (i:Z) value := St64T 0 (Var 4) (utf8Index i) value.
Definition utf8Guard (last:Z) := Ite (Compare Ule (Len64T 0 (Var 4)) (utf8Index last)) (Stop(Const(W 0))) Skip.
Definition utf8Return (n:Z) := Return [Binary BAdd (Var 1) (Const(W n))].
Definition utf8Arm1 := Seq (utf8Guard 0) (Seq (utf8Byte 0 (Var 2)) (utf8Return 1)).
Definition utf8Arm2 := Seq (utf8Guard 1)
  (Seq (utf8Byte 0 (utf8Lead 192 6)) (Seq (utf8Byte 1 (utf8Tail 0)) (utf8Return 2))).
Definition utf8Arm3 := Seq (utf8Guard 2)
  (Seq (utf8Byte 0 (utf8Lead 224 12)) (Seq (utf8Byte 1 (utf8Tail 6))
    (Seq (utf8Byte 2 (utf8Tail 0)) (utf8Return 3)))).
Definition utf8Arm4 := Seq (utf8Guard 3)
  (Seq (utf8Byte 0 (utf8Lead 240 18)) (Seq (utf8Byte 1 (utf8Tail 12))
    (Seq (utf8Byte 2 (utf8Tail 6)) (Seq (utf8Byte 3 (utf8Tail 0)) (utf8Return 4))))).
Definition utf8PutBody :=
  Seq (Assign 3 (Binary BAdd (Var 0) (Var 1)))
  (Seq (Assign 4 (Binary BShr (Var 0) (Const(W 40))))
  (Seq (Assign 5 (Binary BShl (Binary BShr (Var 0) (Const(W 40))) (Const(W 40))))
  (Seq (Ite (Compare Ult (Var 2) (Const(W 128))) utf8Arm1 Skip)
  (Seq (Ite (Compare Ult (Var 2) (Const(W 2048))) utf8Arm2 Skip)
  (Seq (Ite (Compare Ult (Var 2) (Const(W 65536))) utf8Arm3 Skip) utf8Arm4))))).
Definition exactUtf8Put := FunDecl 3 6 utf8PutBody.
End AguaLFrontUtf8Code.
