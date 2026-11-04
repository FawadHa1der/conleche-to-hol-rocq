(** Finite physical result slots above the descriptor/ROM area. Result
    writes are disjoint from other result slots, stack, arrays, descriptors
    and globals; coordinates are derived from the real table offsets. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaLCompilerLeaf AguaLCompileContext AguaLHeapView AguaLResultsContract
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLProtectedMemory.
Import X64Words X64 X64Memory X64Frames AguaLCompilerLeaf AguaLCompileContext AguaLHeapView AguaLResultsContract
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLProtectedMemory.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalResultRegions.
Definition ResultAddresses G (A:word->Prop) := forall q,A q -> InResult G (Z.to_nat (U q)).
Lemma result_cell G j b : maxRes<=j<nres (layoutTable G) -> b<8 -> InResult G (resultAddress G j+b).
Proof. unfold InResult,resultAddress,globalStart,nxres; lia. Qed.
Lemma physical_result_addr G c d j : tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  resultAddr c d j=address (resultAddress G j).
Proof.
  intros T R; change (descriptor d (tResultOffset (tab c) j)=address (resultAddress G j)); rewrite T.
  rewrite (@descriptor_table_cell G d) by exact R; change (tableCell G (resOff (layoutTable G) j)=address (resultAddress G j)).
  unfold tableCell; rewrite <-result_offset; reflexivity.
Qed.
Theorem result_region_addresses G j : LayoutOk G -> maxRes<=j<nres (layoutTable G) ->
  ResultAddresses G (region (address (resultAddress G j)) 8).
Proof.
  intros L J q [b [B Eq]]; subst q; rewrite coordinate_offset.
  - apply result_cell; assumption.
  - apply table_address_bound with (G:=G); [exact L|apply result_in_table,result_cell; assumption].
Qed.
Lemma result_addresses_writable G A top q : ResultAddresses G A -> A q -> WritableAddress G top q.
Proof. intros Addr Q; unfold WritableAddress,Writable; right; right; left; apply Addr,Q. Qed.
Lemma result_not_descriptor G x : x<descriptorEnd G -> ~InResult G x.
Proof. unfold InResult,resultStart; lia. Qed.
Lemma result_not_global G x : InGlobal G x -> ~InResult G x.
Proof. apply global_not_result. Qed.
Lemma result_not_array G x : LayoutOk G -> InArrays G x -> ~InResult G x.
Proof. intros L Arr Res; exact (@layout_table_array G L x (result_in_table Res) Arr). Qed.
Lemma result_region_disjoint G j q b : LayoutOk G -> maxRes<=j<nres (layoutTable G) ->
  maxRes<=q<nres (layoutTable G) -> j<>q -> b<8 ->
  ~region (address (resultAddress G j)) 8 (offset (address (resultAddress G q)) b).
Proof.
  intros L J Q Other B [i [I Eq]]; rewrite !address_offset in Eq.
  apply address_injective in Eq.
  - unfold resultAddress in Eq; lia.
  - apply table_address_bound with (G:=G); [exact L|apply result_in_table,result_cell; assumption].
  - apply table_address_bound with (G:=G); [exact L|apply result_in_table,result_cell; assumption].
Qed.
Print Assumptions result_region_addresses.
Print Assumptions result_region_disjoint.
End AguaLPhysicalResultRegions.
