(** Exact table-initialization instruction generation from Compiler/Abi.lean.
    Setup values are expanded into MOV/ADD/store instructions; they are not
    new machine primitives. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLTable AguaLCompilerLeaf AguaLCompileExpr AguaLAbiLayout.
Import ListNotations X64Words X64 X64Parse AguaLTable AguaLCompilerLeaf AguaLCompileExpr AguaLAbiLayout.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiStores.
Inductive setupValue := SetupReg (r:reg) | SetupImm (w:word) | SetupAddr (off:nat).
Definition setupCode off v := match v with
| SetupReg r=>[movMR (slot R8 (Z.of_nat off)) r]
| SetupImm w=>[movRI RAX w;movMR (slot R8 (Z.of_nat off)) RAX]
| SetupAddr addr=>[movRI RAX (W (Z.of_nat addr));Instruction (Bin Add (Reg RAX) (RM (Reg R8)));
    movMR (slot R8 (Z.of_nat off)) RAX] end.
Fixpoint storesCode off vs := match vs with []=>[]|v::vs=>setupCode off v++storesCode (off+8) vs end.
Fixpoint littleEndian bs : Z := match bs with []=>0%Z|b::bs=>(UB b+256*littleEndian bs)%Z end.
Definition romWord bs := W (littleEndian (bs++repeat (B 0) (8-List.length bs))).
Fixpoint romVals bs := match bs with
| b0::b1::b2::b3::b4::b5::b6::b7::bs=>SetupImm (romWord [b0;b1;b2;b3;b4;b5;b6;b7])::romVals bs
| []=>[]|bs=>[SetupImm (romWord bs)] end.
Definition abiBase t p := if p<?nbuf t then if Nat.eqb p 0 then SetupReg RDI else SetupReg RDX
  else if p<?nb t then SetupAddr (abiSlot*slotOf t p) else SetupAddr (abiOff t p).
Definition abiLen t p := if p<?nbuf t then if Nat.eqb p 0 then SetupReg RSI else SetupReg RCX
  else if p<?nb t then SetupImm (W (Z.of_nat abiSlot)) else SetupImm (W (Z.of_nat (abiSz t (wAt t p)))).
Definition abiLen32 t p := if p<?nb t then SetupImm (W 0) else SetupImm (W (Z.of_nat (2*abiSz t (wAt t p)))).
Definition abiVals t := [SetupAddr (abiSlot+abiStack);SetupAddr abiSlot]++
  map (abiBase t) (seq 0 (nb t+nw t))++map (abiLen t) (seq 0 (nb t+nw t))++
  map (abiLen32 t) (seq 0 (nb t+nw t))++romVals (AguaLTable.rom t).
Definition setupValueOf registers v := match v with
| SetupReg r=>registers r|SetupImm w=>w|SetupAddr off=>W (U (registers R8)+Z.of_nat off) end.
Definition noRax v := match v with SetupReg r=>r<>RAX|_=>True end.
Theorem rom_values_no_rax : forall bs,Forall noRax (romVals bs).
Proof.
  fix IH 1; intros [|a bs]; [constructor|].
  destruct bs as [|b bs]; [repeat constructor|].
  destruct bs as [|c bs]; [repeat constructor|].
  destruct bs as [|d bs]; [repeat constructor|].
  destruct bs as [|e bs]; [repeat constructor|].
  destruct bs as [|f bs]; [repeat constructor|].
  destruct bs as [|g bs]; [repeat constructor|].
  destruct bs as [|h bs]; [repeat constructor|].
  cbn [romVals]; constructor; [exact I|apply IH].
Qed.
Theorem abi_values_no_rax t : Forall noRax (abiVals t).
Proof.
  unfold abiVals; rewrite !Forall_app; repeat split.
  - repeat constructor.
  - apply Forall_forall; intros v In; apply in_map_iff in In as [p [<- _]].
    unfold abiBase; destruct (p<?nbuf t), (Nat.eqb p 0), (p<?nb t); cbn [noRax]; auto; discriminate.
  - apply Forall_forall; intros v In; apply in_map_iff in In as [p [<- _]].
    unfold abiLen; destruct (p<?nbuf t), (Nat.eqb p 0), (p<?nb t); cbn [noRax]; auto; discriminate.
  - apply Forall_forall; intros v In; apply in_map_iff in In as [p [<- _]].
    unfold abiLen32; destruct (p<?nb t); exact I.
  - apply rom_values_no_rax.
Qed.
Print Assumptions abi_values_no_rax.
End AguaLAbiStores.
