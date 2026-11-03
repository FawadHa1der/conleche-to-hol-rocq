(** The compiler's executable allocation checks establish the finite
    register invariants required by the command proofs. These facts hold
    for computed functionAllocation, including its empty fallback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64 X64Frames AguaL AguaLGen AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters
  AguaLAllocationFacts AguaLFunctionAllocation.
Import ListNotations X64 X64Frames AguaLGen AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters
  AguaLAllocationFacts AguaLFunctionAllocation.
Set Implicit Arguments.
Module AguaLFunctionAllocationFacts.
Lemma regEq_true r q : regEq r q=true -> r=q.
Proof. unfold regEq; destruct (reg_eq_dec r q); congruence. Qed.
Lemma regEq_refl r : regEq r r=true.
Proof. unfold regEq; destruct (reg_eq_dec r r); congruence. Qed.
Lemma nodupRegs_sound rs : nodupRegs rs=true -> NoDup rs.
Proof.
  induction rs as [|r rs IH]; cbn [nodupRegs]; [intro; constructor|]. rewrite andb_true_iff,negb_true_iff; intros [No Rest]; constructor.
  - intro R; assert (Yes : existsb (regEq r) rs=true) by (apply existsb_exists; exists r; split; [exact R|apply regEq_refl]); congruence.
  - apply IH,Rest.
Qed.
Lemma nodupNat_sound xs : nodupNat xs=true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; cbn [nodupNat]; [intro; constructor|]. rewrite andb_true_iff,negb_true_iff; intros [No Rest]; constructor.
  - intro X; assert (Yes : existsb (Nat.eqb x) xs=true) by (apply existsb_exists; exists x; split; [exact X|apply Nat.eqb_refl]); congruence.
  - apply IH,Rest.
Qed.
Lemma allocOk_components np al : allocOk np al=true ->
  (forall x r,In (x,r) al -> In r allocRegisters /\ ((np<=x)%nat \/ nth_error argRegs x=Some r)) /\
  NoDup (map (@snd nat reg) al) /\ NoDup (map (@fst nat reg) al).
Proof.
  unfold allocOk; rewrite !andb_true_iff; intros [[[Members Registers] Vars] Params]; split; [|split].
  - intros x r Member; apply forallb_forall with (x:=(x,r)) in Members; [|exact Member].
    cbn [fst snd] in Members; apply andb_true_iff in Members; destruct Members as [Reg Param]; split; [apply containsReg_member,Reg|].
    apply orb_true_iff in Param; destruct Param as [Param|Param].
    + left; apply Nat.leb_le,Param.
    + right; unfold optionRegEq in Param; destruct (nth_error argRegs x) as [q|] eqn:Arg; [|discriminate].
      apply regEq_true in Param; subst q; reflexivity.
  - apply nodupRegs_sound,Registers.
  - apply nodupNat_sound,Vars.
Qed.
Lemma allocRegisters_reserved r : In r allocRegisters -> ~scratch r /\ r<>RSP /\ r<>R15.
Proof. cbn [allocRegisters In]; unfold scratch; intuition congruence. Qed.
Lemma tierFree_registers tier al : tierFree tier al=true -> tier<>None -> forall x r,In (x,r) al -> r<>RSI.
Proof.
  destruct tier as [y|]; [|tauto]. cbn [tierFree]; rewrite andb_true_iff; intros [_ All] _ x r R.
  apply forallb_forall with (x:=(x,r)) in All; [|exact R]; cbn [snd] in All.
  intro Eq; subst r; rewrite regEq_refl in All; discriminate.
Qed.
Theorem function_allocation_good c fd : allocation c=functionAllocation fd -> tierVariable c=tierOf fd -> AllocationGood c.
Proof.
  intros Alloc Tier; unfold functionAllocation in Alloc; destruct (negb (AguaLAllocationUses.AguaLAllocationUses.stmtCalls (AguaL.body fd)) &&
    allocOk (AguaL.nparams fd) (leafAllocation fd) && tierFree (tierOf fd) (leafAllocation fd)) eqn:Selected.
  - apply andb_true_iff in Selected; destruct Selected as [Selected Free]; apply andb_true_iff in Selected; destruct Selected as [_ Ok].
    destruct (@allocOk_components (AguaL.nparams fd) (leafAllocation fd) Ok) as [Members [ND Vars]]; constructor; [rewrite Alloc; exact ND|].
    intros x r Lookup; rewrite Alloc in Lookup; pose proof (@lookupAlloc_member x (leafAllocation fd) r Lookup) as Member.
    destruct (Members x r Member) as [Reg _]; destruct (allocRegisters_reserved Reg) as [Scratch [SP Table]]; repeat split; try assumption.
    intro HasTier; eapply tierFree_registers; [exact Free|rewrite <-Tier; exact HasTier|exact Member].
  - constructor; [rewrite Alloc; constructor|intros x r Lookup; rewrite Alloc in Lookup; discriminate].
Qed.
Print Assumptions function_allocation_good.
End AguaLFunctionAllocationFacts.
