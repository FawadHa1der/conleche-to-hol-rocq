(** Direct users of the cursor. There are two exits in rom_lit,
    both covered. For nat_pred_lit the offset at the call is one
    past the cursor. The successful high/low array store establishes
    exactly the extra capacity required for that increment. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLFrontPoolAppendFrame
  AguaLPendingDriver AguaLPendingScratchPool AguaLPendingSliceOwners
  AguaLPendingSliceCursor AguaCheckerSourceProgram
  AguaCheckerSourcePart032 AguaCheckerSourcePart033 AguaCheckerSourcePart034
  AguaCheckerSourcePart035 AguaCheckerSourcePart045 AguaCheckerSourcePart047
  AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLFrontPoolAppendFrame
  AguaLPendingDriver AguaLPendingScratchPool AguaLPendingSliceOwners
  AguaLPendingSliceCursor.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceDirect.
Local Notation P := AguaCheckerSourceProgram.

Definition direct owner := existsb (String.eqb owner)
  ["nat_add_lit";"nat_land_lit";"nat_lor_lit";"nat_mul_lit";"nat_shl_lit";
   "nat_shr_lit";"nat_sub_lit";"nat_xor_lit";"rom_lit";"spn_ls";"str_ls1";"nat_pred_lit"].
Definition load j := Assign j (Ld64 1 (Const (W 0))).
Definition prelude tail :=
  Seq (load 2)
  (Seq (Assign 5 (Binary BShr (Var 2) (Const (W 40))))
  (Seq (Assign 6 (Binary BAnd (Var 2) (Const (W 1099511627775))))
  (Seq (Ite (Compare Ule (Len64T 0 (Var 5)) (Var 6)) (Stop (Const (W 0))) Skip)
  (Seq (St64T 0 (Var 5) (Var 6) (Const (W 1))) tail)))).
Definition Code c :=
  (exists j tail, c = Seq (load j) tail /\ follows j false tail = true) \/
  exists tail, c = prelude tail /\ follows 2 true tail = true.
Lemma pinned owner fd : direct owner = true -> lookup P owner = Some fd -> Code (body fd).
Proof.
  intros Pick Find. unfold direct in Pick. apply existsb_exists in Pick as [name [InNames Equal]].
  apply String.eqb_eq in Equal. subst owner. cbn [List.In] in InNames.
  repeat destruct InNames as [<-|InNames]; try contradiction.
  - change (Some AguaCheckerSourceFn1055 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1081 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1086 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1090 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1115 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1117 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1119 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1125 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1454 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1531 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1549 = Some fd) in Find. injection Find as Eq. subst fd.
    left. unfold load. do 2 eexists. split; reflexivity.
  - change (Some AguaCheckerSourceFn1113 = Some fd) in Find. injection Find as Eq. subst fd.
    right. unfold prelude,load. eexists. split; reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb invoke exec ld64 bound set64.
Lemma loaded k j s t :
  step P (exec P k) (load j) s = Ok (Normal,t) ->
  t = setLoc s j (poolTop (heap s)).
Proof.
  intro Run. cbn [load step evalE bind] in Run.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [x|err] eqn:Read; cbn [bind] in Run; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Top. change (poolTop (heap s) = x) in Top.
  subst x. injection Run as Eq. symmetry. exact Eq.
Qed.
Lemma start k j tail s :
  follows j false tail = true -> Cursor (heap s) -> Verified k (Seq (load j) tail) s.
Proof.
  intros Body Low. split; [exact I|]. intros t Run.
  rewrite (loaded _ j _ _ Run). apply (follow k j false tail _ Body).
  unfold Saved. cbn [addr setLoc heap locals]. rewrite Nat.eqb_refl. exact Low.
Qed.
Lemma extra k tail s : follows 2 true tail = true ->
  PoolSmall (heap s) -> Cursor (heap s) -> Verified k (prelude tail) s.
Proof.
  intros Body Small Low. unfold prelude. split; [exact I|].
  intros a First. rewrite (loaded _ 2 _ _ First).
  split; [exact I|]. intros b Second. cbn [step evalE bind] in Second.
  injection Second as B. subst b.
  split; [exact I|]. intros c Third. cbn [step evalE bind] in Third.
  injection Third as C. subst c.
  split; [split;exact I|]. intros d Guard.
  cbn [step evalC evalCmp evalE bind] in Guard.
  lazymatch type of Guard with
  | context [?u <=? ?v] =>
      destruct (u <=? v); cbn [step evalE bind] in Guard; [discriminate|]
  end.
  injection Guard as D. subst d.
  split; [exact I|]. intros t Store.
  cbn [step evalE bind heap locals setLoc Nat.eqb] in Store.
  set (x := poolTop (heap s)).
  lazymatch type of Store with
  | context [bound ?index ?array] =>
      destruct (bound index array) eqn:Room; [|discriminate]
  end.
  change (bound (poolIndex x) (words (heap s) (tierA 0 (poolTier x))) = true) in Room.
  injection Store as Last. subst t. apply (follow k 2 true tail _ Body).
  unfold Saved,Flag. cbn [addr locals heap setHeap setLoc Nat.eqb].
  rewrite read_word_set64_other by discriminate.
  intros Off. rewrite pool_slice_tier; [exact (Low Off)|].
  unfold bound in Room. apply Z.ltb_lt in Room.
  pose proof (pool_small_selected (heap s) (poolTier x) Small).
  change (U (poolIndex x) + U (W 1) < 1099511627776).
  rewrite one_unsigned. lia.
Qed.

Theorem covered : Covers direct.
Proof.
  intros owner fd k s Pick Find Small Low.
  destruct (pinned _ _ Pick Find) as [(j & tail & Layout & Body)|(tail & Layout & Body)].
  - rewrite Layout. exact (start k j tail s Body Low).
  - rewrite Layout. exact (extra k tail s Body Small Low).
Qed.
Theorem remaining input pins m :
  AtEntries input pins direct -> Rest input pins m direct -> Remaining input pins m.
Proof. exact (AguaLPendingSliceCursor.reduce _ _ _ _ covered). Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> AtEntries input pins direct -> Rest input pins m direct -> Ready m.
Proof.
  intros Hand At Other.
  exact (AguaLPendingSliceOwners.ready _ _ _ _ Hand (remaining _ _ _ At Other)).
Qed.
End AguaLPendingSliceDirect.
Print Assumptions AguaLPendingSliceDirect.pinned AguaLPendingSliceDirect.covered
  AguaLPendingSliceDirect.remaining AguaLPendingSliceDirect.ready.
