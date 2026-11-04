(** The actual tail selector permits register arguments only. Releasing
    the caller frame preserves those registers and supplies IncomingABI
    without constructing a fictitious CALL or a second return word. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame AguaL AguaLCompileContext AguaLCallArguments AguaLAllocatedParameters AguaLWFCalleeEntry.
Import ListNotations X64Words X64 X64RegFrame AguaLCompileContext AguaLCallArguments AguaLAllocatedParameters AguaLWFCalleeEntry.
Set Implicit Arguments.
Module AguaLTailIncomingABI.
Lemma argument_not_stack r : In r argRegs -> r<>RSP.
Proof. cbn [argRegs In]; intuition congruence. Qed.
Theorem tail_incoming_abi c fd args vs d u : registerArguments args=true -> List.length args=List.length vs ->
  List.length vs=AguaL.nparams fd -> CallValues c args d vs -> RegFrame (oneReg RSP) d u -> IncomingABI fd vs u.
Proof.
  intros Mode ArgsCount Count Values Frame.
  assert (Small:(AguaL.nparams fd<=?List.length argRegs)%nat=true) by (unfold registerArguments in Mode; rewrite <-Count,<-ArgsCount; exact Mode).
  unfold CallValues in Values; rewrite Mode in Values; constructor.
  - rewrite Small; intros j r Arg.
    destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r Arg) as [J At].
    assert (Value:nth_error vs j=Some (nth j vs (W 0))) by (apply nth_error_nth'; lia).
    destruct (Values j _ Value) as [r' [At' V]]; rewrite At in At'; inversion At'; subst r'.
    rewrite (rf_regs Frame r); [exact V|].
    unfold oneReg; intro Eq; apply (argument_not_stack (nth_error_In _ _ At)); exact Eq.
  - apply Nat.leb_le in Small; intro Many; lia.
Qed.
Print Assumptions tail_incoming_abi.
End AguaLTailIncomingABI.
