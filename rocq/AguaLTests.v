(** Executable L regressions. The first two are the exact find_byte guards in
    pinned ConAgua/L/Examples.lean; IN is the real name 243 from Layout.lean.
    Additional checks cover ascending overlapping copy and short-circuiting. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Module AguaLTests.
Definition inputName : nat := 243.
Definition findLoop := While (Compare Ult (Var 0) (Len8 inputName))
  (Seq (Ite (Compare Eq (Ld8 inputName (Var 0)) (Var 1))
          (Return [Var 0]) Skip)
    (Assign 0 (Binary BAdd (Var 0) (Const (W 1))))).
Definition findByte := FunDecl 2 2 (Seq findLoop (Return [Len8 inputName])).
Definition findProg : program := [("find_byte",findByte)].
Definition hello : mem := Mem
  (fun a=>if Nat.eqb a inputName then [B 104;B 101;B 108;B 108;B 111] else [])
  (fun _=>[]) (fun _=>W 0).
Definition returnWords (r : result (list word * mem)) := match r with Ok (vs,_)=>Some (map U vs) | Error _=>None end.
Example upstream_find_byte_hit :
  returnWords (run findProg 100 "find_byte" [W 0;W 108] hello) = Some [2].
Proof. vm_compute; reflexivity. Qed.
Example upstream_find_byte_end :
  returnWords (run findProg 100 "find_byte" [W 4;W 108] hello) = Some [5].
Proof. vm_compute; reflexivity. Qed.
Example find_byte_exhaustion :
  run findProg 1 "find_byte" [W 0;W 108] hello = Error OutOfFuel.
Proof. vm_compute; reflexivity. Qed.
Definition copyHeap := Mem (fun _=>[]) (fun _=>[W 1;W 2;W 3;W 4]) (fun _=>W 0).
Example overlapping_copy_is_ascending :
  map U (words (copy64 copyHeap (tier0 0) (W 1) (tier0 0) (W 0) 3) (tier0 0)) = [1;1;1;1].
Proof. vm_compute; reflexivity. Qed.
Example short_circuit_avoids_bad_index :
  evalC (CAnd (Compare Eq (Const (W 0)) (Const (W 1)))
    (Compare Eq (Ld8 inputName (Const (W (-1)))) (Const (W 0))))
    (State hello (localsInit [])) = Ok false.
Proof. vm_compute; reflexivity. Qed.
Example huge_index_is_rejected_without_unary_conversion :
  getZ [W 1] 18446744073709551615 = None.
Proof. vm_compute; reflexivity. Qed.
End AguaLTests.
