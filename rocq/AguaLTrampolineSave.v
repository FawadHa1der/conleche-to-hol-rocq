(** The four actual external-register stores preceding the trampoline.
    The instruction theorem names the exact byte-memory updates; ownership
    of later slots follows from store ownership, not assumed execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64MemoryOwnership X64Hoare X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLCompileProgram.
Import ListNotations X64Words X64 X64Parse X64MemoryOwnership X64Hoare X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLCompileProgram.
Set Implicit Arguments.
Module AguaLTrampolineSave.
Definition saveCode t np := [movMR (slot RDI (saveOffset t np)) R15;movMR (slot RDI (saveOffset t np+8)) RBX;
  movMR (slot RDI (saveOffset t np+16)) R12;movMR (slot RDI (saveOffset t np+24)) R13].
Definition saveState t np d :=
  let d1:=storedValue 8 d (slot RDI (saveOffset t np)) (regs d R15) in
  let d2:=storedValue 8 d1 (slot RDI (saveOffset t np+8)) (regs d RBX) in
  let d3:=storedValue 8 d2 (slot RDI (saveOffset t np+16)) (regs d R12) in
  storedValue 8 d3 (slot RDI (saveOffset t np+24)) (regs d R13).
Lemma store_load_owned d a v b : (exists old,load 8 (dmem d) (addr d b)=Some old) ->
  exists old,load 8 (dmem (storedValue 8 d a v)) (addr (storedValue 8 d a v) b)=Some old.
Proof. intro Owned; eapply ownership_load; [apply store_ownership|exact Owned]. Qed.
Theorem save_correct t np d :
  (exists old,load 8 (dmem d) (addr d (slot RDI (saveOffset t np)))=Some old) ->
  (exists old,load 8 (dmem d) (addr d (slot RDI (saveOffset t np+8)))=Some old) ->
  (exists old,load 8 (dmem d) (addr d (slot RDI (saveOffset t np+16)))=Some old) ->
  (exists old,load 8 (dmem d) (addr d (slot RDI (saveOffset t np+24)))=Some old) ->
  Triple (saveCode t np) (fun u=>u=d) (fun u=>u=saveState t np d).
Proof.
  intros O0 O1 O2 O3; unfold saveCode.
  change (Triple ([movMR (slot RDI (saveOffset t np)) R15]++
    [movMR (slot RDI (saveOffset t np+8)) RBX;movMR (slot RDI (saveOffset t np+16)) R12;movMR (slot RDI (saveOffset t np+24)) R13])
    (fun u=>u=d) (fun u=>u=saveState t np d)).
  eapply triple_bind; [apply word_store_exact; [reflexivity|exact O0]|]. intros u ->.
  change (Triple ([movMR (slot RDI (saveOffset t np+8)) RBX]++
    [movMR (slot RDI (saveOffset t np+16)) R12;movMR (slot RDI (saveOffset t np+24)) R13])
    (fun u=>u=storedValue 8 d (slot RDI (saveOffset t np)) (regs d R15)) (fun u=>u=saveState t np d)).
  eapply triple_bind; [apply word_store_exact; [reflexivity|apply store_load_owned,O1]|]. intros u ->.
  change (Triple ([movMR (slot RDI (saveOffset t np+16)) R12]++[movMR (slot RDI (saveOffset t np+24)) R13])
    (fun u=>u=storedValue 8 (storedValue 8 d (slot RDI (saveOffset t np)) (regs d R15)) (slot RDI (saveOffset t np+8)) (regs d RBX))
    (fun u=>u=saveState t np d)).
  eapply triple_bind; [apply word_store_exact; [reflexivity|apply store_load_owned,store_load_owned,O2]|]. intros u ->.
  apply word_store_exact; [reflexivity|apply store_load_owned,store_load_owned,store_load_owned,O3].
Qed.
Lemma save_registers t np d r : regs (saveState t np d) r=regs d r.
Proof. reflexivity. Qed.
Lemma save_ownership t np d : PreservesOwnership (dmem d) (dmem (saveState t np d)).
Proof. unfold saveState; cbn [storedValue dmem setMem]; repeat (eapply ownership_trans; [|apply store_ownership]); apply ownership_refl. Qed.
Print Assumptions save_correct.
End AguaLTrampolineSave.
