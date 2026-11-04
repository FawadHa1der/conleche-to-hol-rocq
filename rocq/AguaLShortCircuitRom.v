(** The executable ROM matcher uses a short-circuit conditional. These
    equations retain the original eager conjunction specification exactly;
    no ROM position or emitted offset changes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLCompileExpr.
Import X64Words AguaLCompileExpr.
Module AguaLShortCircuitRom.
Fixpoint eagerBytePrefix (a b:list byte) := match a,b with
  | nil,_=>true | _::_,nil=>false
  | x::xs,y::ys=>Z.eqb (UB x) (UB y) && eagerBytePrefix xs ys end.
Fixpoint eagerRomIdx d bytes : nat := match bytes with
  | nil=>0 | b::bs=>if eagerBytePrefix d (b::bs) then 0 else Datatypes.S (eagerRomIdx d bs) end.
Theorem byte_prefix_spec a b : bytePrefix a b=eagerBytePrefix a b.
Proof. reflexivity. Qed.
Theorem rom_index_spec d bytes : romIdx d bytes=eagerRomIdx d bytes.
Proof. reflexivity. Qed.
Print Assumptions rom_index_spec.
End AguaLShortCircuitRom.
