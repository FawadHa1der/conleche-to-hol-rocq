(** Exact separation of writable global cells from descriptors, ROM,
    arrays, and other globals, derived from the upstream physical layout. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLProtectedMemory.
Import X64Words X64 X64Memory X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLProtectedMemory.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalGlobalRegions.
Definition GlobalCell G g x := globalAddress G g<=x /\ x<globalAddress G g+8.
Lemma address_injective x y : (Z.of_nat x<wordModulus)%Z -> (Z.of_nat y<wordModulus)%Z -> address x=address y -> x=y.
Proof. intros X Y E; apply (f_equal U) in E; rewrite !address_value in E by assumption; lia. Qed.
Lemma global_region_coordinate G g q : LayoutOk G -> g<ng (layoutTable G) ->
  region (address (globalAddress G g)) 8 q -> GlobalCell G g (Z.to_nat (U q)).
Proof.
  intros L Gg [i [I Eq]]; subst q; rewrite coordinate_offset; [unfold GlobalCell; lia|].
  apply table_address_bound with (G:=G); [exact L|apply global_in_table,global_cell; assumption].
Qed.
Lemma global_region_writable G g top q : LayoutOk G -> g<ng (layoutTable G) ->
  region (address (globalAddress G g)) 8 q -> WritableAddress G top q.
Proof.
  intros L Gg Reg; pose proof (@global_region_coordinate G g q L Gg Reg) as C; unfold WritableAddress,Writable.
  right; right; right; unfold GlobalCell,globalAddress,InGlobal in *; lia.
Qed.
Lemma global_region_away G g x : LayoutOk G -> g<ng (layoutTable G) -> (Z.of_nat x<wordModulus)%Z ->
  ~GlobalCell G g x -> ~region (address (globalAddress G g)) 8 (address x).
Proof. intros L Gg B N R; apply N; pose proof (@global_region_coordinate G g (address x) L Gg R) as H; now rewrite bounded_coordinate in H by exact B. Qed.
Lemma descriptor_not_global_cell G g x : x<descriptorEnd G -> ~GlobalCell G g x.
Proof. unfold GlobalCell,globalAddress,globalStart,resultStart; lia. Qed.
Lemma array_not_global_cell G g x : LayoutOk G -> g<ng (layoutTable G) -> InArrays G x -> ~GlobalCell G g x.
Proof.
  intros L Gg Arr Cell; apply (@layout_table_array G L x); [|exact Arr]. apply global_in_table.
  unfold InGlobal,GlobalCell,globalAddress in *; lia.
Qed.
Lemma other_global_not_cell G g h i : h<>g -> i<8 -> ~GlobalCell G g (globalAddress G h+i).
Proof. unfold GlobalCell,globalAddress; lia. Qed.
Lemma base_cell_descriptor G p i : p<nb (layoutTable G)+nw (layoutTable G) -> i<8 -> baseAddress G p+i<descriptorEnd G.
Proof. unfold baseAddress,descriptorEnd; lia. Qed.
Lemma length_cell_descriptor G p i : p<nb (layoutTable G)+nw (layoutTable G) -> i<8 -> lengthAddress G p+i<descriptorEnd G.
Proof. unfold lengthAddress,descriptorEnd; lia. Qed.
Lemma halves_cell_descriptor G p i : p<nb (layoutTable G)+nw (layoutTable G) -> i<8 -> halvesAddress G p+i<descriptorEnd G.
Proof. unfold halvesAddress,descriptorEnd; lia. Qed.
Lemma rom_byte_descriptor G i : i<List.length (rom (layoutTable G)) -> romStart G+i<descriptorEnd G.
Proof. intro I; pose proof (rom_padded (layoutTable G)); unfold romStart,descriptorEnd; lia. Qed.
Print Assumptions global_region_writable.
Print Assumptions array_not_global_cell.
End AguaLPhysicalGlobalRegions.
