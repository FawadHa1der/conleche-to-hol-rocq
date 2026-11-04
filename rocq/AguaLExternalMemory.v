(** The external caller stack and table-save area are protected by the
    compiler's physical Pres relation. No global order of regions is used. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory.
Import X64Words X64 X64Memory X64MemoryFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory.
Set Implicit Arguments.
Module AguaLExternalMemory.
Definition ExternalBlock G base size := forall x,(base<=x<base+size)%nat ->
  ~InStack G x /\ ~InArrays G x /\ ~InTable G x.
Theorem external_load_preserved G top m m' base size i : Pres G top m m' -> (top<=stackHigh G)%nat ->
  ExternalBlock G base size -> (Z.of_nat (base+size)<wordModulus)%Z -> (i+8<=size)%nat ->
  load 8 m' (address (base+i))=load 8 m (address (base+i)).
Proof.
  intros P Top Outside Fit Index; apply load_ext; intros b Byte; rewrite address_offset.
  destruct (Outside (base+i+b)%nat ltac:(lia)) as [Stack [Arrays Table]].
  apply (pres_same P); [lia| |exact Arrays| |].
  - intros [Lo Hi]; apply Stack; unfold InStack; lia.
  - intro R; apply Table,result_in_table,R.
  - intro V; apply Table,global_in_table,V.
Qed.
Theorem save_area_external G size :
  (forall x,(tableEnd G<=x<tableEnd G+size)%nat -> ~InStack G x /\ ~InArrays G x) ->
  ExternalBlock G (tableEnd G) size.
Proof. intros Outside x Bounds; destruct (Outside x Bounds) as [Stack Arrays]; split; [exact Stack|split; [exact Arrays|unfold InTable; lia]]. Qed.
Print Assumptions external_load_preserved.
End AguaLExternalMemory.
