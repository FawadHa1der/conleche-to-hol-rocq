(** Complete actual growth execution, from the original heap through its
    real room check, clearing, sweep and both marked-entry reinsertion ranges. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowZeroCode
  AguaLArenaGrowClear AguaLArenaGrowClearModel AguaLArenaGrowTail.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowZeroCode AguaLArenaGrowClear
  AguaLArenaGrowClearModel AguaLArenaGrowTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowComplete.
Definition growCode sa kind := Seq (growHead sa) (Seq (growZeroLoop sa) (growTail sa kind)).
Definition growRoom sa tier m := U (add (slotOffset sa m tier) (mul (mul (slotCount sa m tier) (W 2)) (W 2)))<=
  U (sub (len64 m (tierA sa tier)) (W 2)).
Definition growMemory sa kind tier m :=
  let n:=slotCount sa m tier in let off:=slotOffset sa m tier in
  if U (sub (len64 m (tierA sa tier)) (W 2))<?U (add off (mul (mul n (W 2)) (W 2))) then None else
  let cleared:=clearMemory sa tier m in
  afterClear kind (tierA sa tier) (mul n (W 2)) n (add off (W 2))
    (mul (readWord cleared (tier0 1) (W 62)) tier) cleared.
Definition GrowFrame s t := forall j,j=0%nat \/ (21<j)%nat -> locals t j=locals s j.
Local Opaque U W add mul sub.
Lemma grow_code_split p k sa kind s : step p k (growCode sa kind) s=
  step p k (Seq (growClear sa) (growTail sa kind)) s.
Proof.
  cbn [growCode growClear step]; destruct (step p k (growHead sa) s) as [[r first]|err];
    cbn [bind]; [destruct r|]; reflexivity.
Qed.
Lemma grow_clear_room p fuel sa s r t : step p (exec p fuel) (growClear sa) s=Ok (r,t) ->
  growRoom sa (locals s 0) (heap s).
Proof.
  intro Run; cbn [growClear step] in Run.
  destruct (step p (exec p fuel) (growHead sa) s) as [[signal mid]|err] eqn:Head;
    cbn [bind] in Run; [|discriminate].
  destruct (grow_head_success p (exec p fuel) sa s signal mid Head) as [Signal [State Room]]; exact Room.
Qed.
Lemma grow_memory_tail sa kind s : growRoom sa (locals s 0) (heap s) ->
  growMemory sa kind (locals s 0) (heap s)=tailModel sa kind (clearState sa s).
Proof.
  intro Room; unfold growMemory; rewrite (proj2 (Z.ltb_ge _ _) Room).
  unfold tailModel; rewrite clear_state_memory.
  rewrite (clear_state_local sa s 0%nat),(clear_state_local sa s 1%nat),
    (clear_state_local sa s 2%nat),(clear_state_local sa s 5%nat) by discriminate; reflexivity.
Qed.
Lemma clear_full_frame sa s : GrowFrame s (clearState sa s).
Proof.
  unfold GrowFrame; intros j Keep; rewrite clear_state_local by lia.
  cbn [growHeadState growHead1State growHead2State growHead3State setLoc setHeap locals].
  repeat match goal with |- context [Nat.eqb j ?k]=>rewrite (proj2 (Nat.eqb_neq j k)) by lia end; reflexivity.
Qed.
Theorem grow_complete_success p fuel schema kind s r t : TierLayout schema (heap s) (locals s 0) ->
  step p (exec p fuel) (growCode (slotArray schema) kind) s=Ok (r,t) ->
  r=Normal /\ growMemory (slotArray schema) kind (locals s 0) (heap s)=Some (heap t) /\ GrowFrame s t.
Proof.
  intros Layout Run; rewrite grow_code_split in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (growClear (slotArray schema)) s) as [[signal mid]|err] eqn:Clear;
    cbn [bind] in Run; [|discriminate].
  pose proof (grow_clear_room p fuel (slotArray schema) s signal mid Clear) as Room.
  destruct (grow_clear_exact p fuel (slotArray schema) s signal mid Clear) as [Signal State]; subst signal mid.
  destruct (grow_tail_success p fuel (slotArray schema) kind (clearState (slotArray schema) s) r t
    (clear_state_positive schema s Layout) Run) as [Signal [Model Frame]].
  split; [exact Signal|]; split; [rewrite grow_memory_tail by exact Room; exact Model|].
  unfold GrowFrame; intros j Keep; rewrite Frame by (unfold TailFrame in Frame; lia); apply clear_full_frame; exact Keep.
Qed.
Print Assumptions grow_complete_success.
End AguaLArenaGrowComplete.
