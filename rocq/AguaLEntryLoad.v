(** The trampoline's real optional register-argument loads establish the
    entry-call readiness contract. Larger argument blocks stay in the
    table and are passed by the actual RSI pointer. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompilerLeaf AguaLCompileContext AguaLTable
  AguaLCompileProgram AguaLEntryArguments AguaLEntryArgumentLayout AguaLEntryIncomingABI AguaLAllocatedParameters AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileContext AguaLTable
  AguaLCompileProgram AguaLEntryArguments AguaLEntryArgumentLayout AguaLEntryIncomingABI AguaLAllocatedParameters AguaLPhysicalLayout.
Set Implicit Arguments.
Module AguaLEntryLoad.
Definition entryLoad t np := if (np<=?List.length argRegs)%nat then loadArgs t 0 (firstn np argRegs) else [].
Lemma argument_address_table G d j : U (regs d R15)=Z.of_nat (tableAddress G) ->
  entryArgAddress (layoutTable G) d j=address (argumentAddress G j).
Proof.
  intro T; unfold entryArgAddress,slot,addr; cbn [base index displacement]; rewrite T.
  unfold argumentAddress,address; rewrite Nat2Z.inj_add,Nat2Z.inj_mul,argument_start_offset; cbn [Z.of_nat]; f_equal; ring.
Qed.
Lemma firstn_unique (xs:list reg) n : NoDup xs -> NoDup (firstn n xs).
Proof.
  revert xs; induction n as [|n IH]; intros xs Unique; [constructor|].
  destruct xs as [|r xs]; [constructor|]; cbn [firstn]. inversion Unique as [|r' xs' NotIn Rest]; subst.
  constructor; [|apply IH,Rest]. intro Member; apply In_nth_error in Member; destruct Member as [j At].
  destruct (@firstn_lookup reg xs n j r At) as [_ Original]; apply NotIn; apply nth_error_In in Original; exact Original.
Qed.
Theorem entry_load_correct G fd vs d : List.length vs=AguaL.nparams fd ->
  U (regs d R15)=Z.of_nat (tableAddress G) ->
  (forall j,(j<List.length vs)%nat -> load 8 (dmem d) (address (argumentAddress G j))=Some (U (nth j vs (W 0)))) ->
  ((List.length argRegs<AguaL.nparams fd)%nat -> regs d RSI=address (argumentStart G)) ->
  Triple (entryLoad (layoutTable G) (AguaL.nparams fd)) (fun u=>u=d)
    (fun u=>RegFrame (fun r=>In r argRegs) d u /\ EntryArgsReady G fd vs u).
Proof.
  intros Count Table Values Pointer; unfold entryLoad; destruct (AguaL.nparams fd<=?List.length argRegs)%nat eqn:Small.
  - assert (Size:List.length (firstn (AguaL.nparams fd) argRegs)=AguaL.nparams fd).
    { rewrite length_firstn,Nat.min_l; [reflexivity|apply Nat.leb_le,Small]. }
    eapply triple_weaken; [intros u E; exact E| |eapply load_args_correct with (vs:=vs)].
    + intros u Loaded; split.
      * eapply rf_weaken; [|exact (loaded_frame Loaded)].
        intros r Member; apply In_nth_error in Member; destruct Member as [j At].
        destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r At) as [_ Original]; apply nth_error_In in Original; exact Original.
      * unfold EntryArgsReady; rewrite Small; intros j r At.
        assert (J:(j<List.length (firstn (AguaL.nparams fd) argRegs))%nat) by (apply nth_error_Some; rewrite At; discriminate).
        pose proof (loaded_values Loaded J) as Value.
        assert (Eq:nth j (firstn (AguaL.nparams fd) argRegs) RAX=r) by (apply nth_error_nth,At).
        rewrite Eq in Value; exact Value.
    + intro Member; apply In_nth_error in Member; destruct Member as [j At].
      destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j R15 At) as [_ Original]; apply nth_error_In in Original.
      cbn [argRegs In] in Original; intuition discriminate.
    + apply firstn_unique. repeat constructor; cbn [In]; intuition discriminate.
    + rewrite Size; lia.
    + intros j J; rewrite argument_address_table by exact Table; apply Values,J.
  - eapply triple_weaken; [intros u E; exact E| |apply triple_nil].
    intros u ->; split; [apply rf_refl|]. unfold EntryArgsReady; rewrite Small; split.
    + apply Pointer; apply Nat.leb_gt,Small.
    + intros j v At; rewrite (Values j); [f_equal; f_equal; apply nth_error_nth,At|apply nth_error_Some; rewrite At; discriminate].
Qed.
Print Assumptions entry_load_correct.
End AguaLEntryLoad.
