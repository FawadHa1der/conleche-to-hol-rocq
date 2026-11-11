(** Exact in-place phase-B layout and table values from Compiler/Abi.lean
    and Final/SeqLayout.lean. The header aliases the former output slot;
    output, seed and byte arrays become empty, as in the pinned source. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStores AguaLAbiValueIndices.
Import ListNotations X64Words AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStores AguaLAbiValueIndices.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequential.
Definition abiSlot64 t a := slotOf t (pos64 t (AguaL.tier0 a)).
Definition seqEmpty out ctlf a := AguaL.tierEq a (AguaL.tier0 out) || AguaL.tierEq a (AguaL.tier0 ctlf).
Definition seqBase t out hdrf ctlf p := if p<?nb t then SetupImm (W 0) else
  if seqEmpty out ctlf (wAt t p) then SetupImm (W 0) else
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then SetupAddr (abiSlot*abiSlot64 t out) else SetupAddr (abiOff t p).
Definition seqLen t out hdrf ctlf hw p := if p<?nb t then SetupImm (W 0) else
  if seqEmpty out ctlf (wAt t p) then SetupImm (W 0) else
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then SetupImm (W (Z.of_nat hw)) else SetupImm (W (Z.of_nat (abiSz t (wAt t p)))).
Definition seqLen32 t out hdrf ctlf hw p := if p<?nb t then SetupImm (W 0) else
  if seqEmpty out ctlf (wAt t p) then SetupImm (W 0) else
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then SetupImm (W (Z.of_nat (2*hw))) else SetupImm (W (Z.of_nat (2*abiSz t (wAt t p)))).
Definition seqVals t out hdrf ctlf hw := [SetupAddr (abiSlot+abiStack);SetupAddr abiSlot]++
  map (seqBase t out hdrf ctlf) (seq 0 (nb t+nw t))++
  map (seqLen t out hdrf ctlf hw) (seq 0 (nb t+nw t))++
  map (seqLen32 t out hdrf ctlf hw) (seq 0 (nb t+nw t))++romVals (rom t).
Definition optionIsNone {A} (o:option A) := match o with None=>true|Some _=>false end.
Definition seqParamsOk t out hdrf ctlf hw :=
  ((((dom64 t (AguaL.tier0 out) && dom64 t (AguaL.tier0 hdrf)) && negb (Nat.eqb hdrf out)) &&
    negb (Nat.eqb hdrf ctlf)) && Nat.leb hw abiWords) &&
  ((Nat.eqb (min64 t (AguaL.tier0 out)) 0 && Nat.eqb (min64 t (AguaL.tier0 ctlf)) 0) && Nat.leb (min64 t (AguaL.tier0 hdrf)) hw) &&
  ((optionIsNone (tbl64 t (AguaL.tier0 out)) && optionIsNone (tbl64 t (AguaL.tier0 hdrf))) && optionIsNone (tbl64 t (AguaL.tier0 ctlf))).
Definition seqLayout t base out hdrf ctlf hw := PhysicalLayout t base
  (fun p=>if p<?nb t then 0 else if seqEmpty out ctlf (wAt t p) then 0 else
    if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then base+abiSlot*abiSlot64 t out else base+abiOff t p)
  (fun p=>if p<?nb t then 0 else if seqEmpty out ctlf (wAt t p) then 0 else
    if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then hw else abiSz t (wAt t p))
  (base+abiSlot) (base+abiSlot+abiStack) 0.
Definition seqMem0 m out hdrf ctlf hw := AguaL.Mem (fun _=>[])
  (fun a=>if seqEmpty out ctlf a then [] else if AguaL.tierEq a (AguaL.tier0 hdrf)
    then firstn hw (AguaL.words m (AguaL.tier0 out)) else AguaL.words m a) (AguaL.globals m).
Definition seqMem m mode plo phi out hdrf ctlf hw lo hi :=
  AguaL.setGlobal (AguaL.setGlobal (AguaL.setGlobal (seqMem0 m out hdrf ctlf hw) plo lo) phi hi) mode (W 2).
Theorem seq_values_length t out hdrf ctlf hw : List.length (seqVals t out hdrf ctlf hw)=List.length (abiVals t).
Proof. unfold seqVals,abiVals; rewrite !length_app,!length_map,!length_seq; reflexivity. Qed.
Theorem seq_values_no_rax t out hdrf ctlf hw : Forall noRax (seqVals t out hdrf ctlf hw).
Proof.
  unfold seqVals; rewrite !Forall_app; repeat split.
  - repeat constructor.
  - apply Forall_forall; intros v V; apply in_map_iff in V as [p [<- _]].
    unfold seqBase; destruct (p<?nb t), (seqEmpty out ctlf (wAt t p)), (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); exact I.
  - apply Forall_forall; intros v V; apply in_map_iff in V as [p [<- _]].
    unfold seqLen; destruct (p<?nb t), (seqEmpty out ctlf (wAt t p)), (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); exact I.
  - apply Forall_forall; intros v V; apply in_map_iff in V as [p [<- _]].
    unfold seqLen32; destruct (p<?nb t), (seqEmpty out ctlf (wAt t p)), (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); exact I.
  - apply rom_values_no_rax.
Qed.
Print Assumptions seq_values_no_rax.
End AguaLAbiSequential.
