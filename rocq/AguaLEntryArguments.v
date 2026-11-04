(** The exact trampoline argument loads preserve memory and all other
    registers and establish each incoming argument register. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLTable
  AguaLCompileProgram AguaLGenObserve AguaLGenContract AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLTable
  AguaLCompileProgram AguaLGenObserve AguaLGenContract AguaLLoadResultStep.
Set Implicit Arguments.
Module AguaLEntryArguments.
Definition entryArgAddress t d j := addr d (slot R15 (args t+8*Z.of_nat j)).
Record LoadedArgs rs i vs d u : Prop := {
  loaded_frame : RegFrame (fun r=>In r rs) d u;
  loaded_values : forall j,(j<List.length rs)%nat -> regs u (nth j rs RAX)=nth (i+j)%nat vs (W 0)
}.
Theorem load_args_correct t rs i vs d : ~In R15 rs -> NoDup rs ->
  (i+List.length rs<=List.length vs)%nat ->
  (forall j,(j<List.length vs)%nat -> load 8 (dmem d) (entryArgAddress t d j)=Some (U (nth j vs (W 0)))) ->
  Triple (loadArgs t i rs) (fun u=>u=d) (fun u=>LoadedArgs rs i vs d u).
Proof.
  revert i d; induction rs as [|r rs IH]; intros i d Reserved Unique Bound Loads.
  - eapply triple_weaken; [intros u E; exact E| |apply triple_nil].
    intros u ->; constructor; [apply rf_refl|intros j J; cbn in J; lia].
  - inversion Unique as [|r' rs' NotIn UniqueRest]; subst r' rs'.
    change (Triple ([movRM r (slot R15 (args t+8*Z.of_nat i))]++loadArgs t (i+1)%nat rs)
      (fun u=>u=d) (fun u=>LoadedArgs (r::rs) i vs d u)).
    eapply triple_bind.
    + apply move_operand_reg with (v:=nth i vs (W 0)). change (option_map W (load 8 (dmem d) (entryArgAddress t d i))=Some (nth i vs (W 0))).
      rewrite Loads by (cbn [List.length] in Bound; lia). cbn [option_map]; rewrite W_U; reflexivity.
    + intros mid Head; eapply triple_weaken; [intros u E; exact E| |eapply IH].
      * intros u Tail; constructor.
        -- eapply rf_weaken; [|eapply rf_trans; [exact (rv_frame Head)|exact (loaded_frame Tail)]].
           intros q [Eq|InRest]; [left; symmetry; exact Eq|right; exact InRest].
        -- intros j J; destruct j as [|j].
           ++ cbn [nth Nat.add]; rewrite (rf_regs (loaded_frame Tail) r NotIn),(rv_value Head),Nat.add_0_r; reflexivity.
           ++ cbn [nth]; rewrite (loaded_values Tail (j:=j)) by (cbn [List.length] in J; lia).
              replace (i+Datatypes.S j)%nat with (i+1+j)%nat by lia; reflexivity.
      * intro R; apply Reserved; right; exact R.
      * exact UniqueRest.
      * cbn [List.length] in Bound; lia.
      * intros j J; rewrite (rf_memory (rv_frame Head)). unfold entryArgAddress.
        rewrite (addr_regFrame (rv_frame Head)); [apply Loads,J|].
        split; [intro Eq; apply Reserved; left; symmetry; exact Eq|exact I].
Qed.
Print Assumptions load_args_correct.
End AguaLEntryArguments.
