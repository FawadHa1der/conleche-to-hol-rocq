(** Record schema and addresses from the pinned arena store library.
    Each tier has its own array; fields of one record are contiguous. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleWords.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSchema.
Record schema := Schema {
  recordArray : nat; slotArray : nat; recordWidth : word; countAddress : word;
  constructorTag : bits 32; wideRecords : bool
}.
Definition nodeCapacity s := if wideRecords s then 1073741824 else 67108864.
Definition makeHandle s t i := if wideRecords s then wideWord t i
  else narrowWord (W (HU (constructorTag s))) t i.
Definition address s i f := add (mul i (recordWidth s)) f.
Definition field s m t i f := readWord m (tierA (recordArray s) t) (address s i f).
Definition count s m t := readWord m (tier0 1) (add (countAddress s) t).
Record SchemaWF s : Prop := {
  width_bound : U (recordWidth s)<=256;
  count_bounds : 2<=U (countAddress s)<4294967296;
  records_slots_distinct : recordArray s<>slotArray s;
  records_ctl_distinct : recordArray s<>1%nat;
  slots_ctl_distinct : slotArray s<>1%nat;
  tag_bound : HU (constructorTag s)<16;
  count_reserved : countAddress s<>W 62 /\ add (countAddress s) (W 1)<>W 62 /\
    countAddress s<>W 1 /\ add (countAddress s) (W 1)<>W 1
}.
Local Opaque U W add mul.
Theorem address_value s i f : SchemaWF s -> U i<1073741824 -> U f<U (recordWidth s) ->
  U (address s i f)=U i*U (recordWidth s)+U f.
Proof.
  intros WF Index Field; pose proof (width_bound s WF) as Width.
  pose proof (U_range i); pose proof (U_range f); pose proof (U_range (recordWidth s)).
  assert (Product:0<=U i*U (recordWidth s)<274877906944) by nia.
  assert (Mul:U (mul i (recordWidth s))=U i*U (recordWidth s)).
  { rewrite mul_unsigned; apply Z.mod_small; unfold wordModulus; lia. }
  unfold address; rewrite add_unsigned,Mul; apply Z.mod_small; unfold wordModulus; nia.
Qed.
Theorem address_injective s i f j g : SchemaWF s -> U i<1073741824 -> U f<U (recordWidth s) ->
  U j<1073741824 -> U g<U (recordWidth s) -> address s i f=address s j g -> i=j /\ f=g.
Proof.
  intros WF I F J G Eq; apply (f_equal U) in Eq; rewrite !address_value in Eq by assumption.
  pose proof (U_range f) as FR; pose proof (U_range g) as GR.
  assert (Width:0<U (recordWidth s)) by lia.
  assert (QI:(U i*U (recordWidth s)+U f)/U (recordWidth s)=U i).
  { rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; lia. }
  assert (QJ:(U j*U (recordWidth s)+U g)/U (recordWidth s)=U j).
  { rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; lia. }
  assert (IJ:U i=U j) by (rewrite <-QI,Eq,QJ; reflexivity).
  split; apply U_injective; [exact IJ|nia].
Qed.
Theorem schema_handle_fit s t i : SchemaWF s -> U t<2 -> U i<nodeCapacity s ->
  U (makeHandle s t i)<hmodulus.
Proof.
  intros WF Tier Index; unfold makeHandle,nodeCapacity in *; destruct (wideRecords s).
  - apply wide_word_fit; assumption.
  - apply narrow_word_fit; [|exact Tier|exact Index].
    rewrite U_W,Z.mod_small; [exact (tag_bound s WF)|].
    pose proof (HU_range (constructorTag s)); unfold hmodulus,wordModulus in *; lia.
Qed.
Print Assumptions address_injective.
End AguaLArenaSchema.
