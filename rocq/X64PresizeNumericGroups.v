(** The three 38-instruction guard and store groups, paired at their
    actual byte offsets. For every operation, both decoders must agree on
    the complete instruction and the next index. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64PresizeBytes X64PresizeBodyBytes
  X64PresizeOps X64PresizeGroups X64PresizeNumericBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64PresizeBytes X64PresizeBodyBytes
  X64PresizeOps X64PresizeGroups X64PresizeNumericBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeNumericGroups.

Definition PairedAt b g i op :=
  exists w, TotalCode b (pos g i) w op /\
    (pos g i + w = pos g (Datatypes.S i))%nat.

Record PairedGroup b g : Prop := {
  jop0 : PairedAt b g 0 (Mov64 (Reg R12) (RM (Reg RBX)));
  jop1 : PairedAt b g 1 (Mov64 (Reg RAX) (RM (Reg R12)));
  jop2 : PairedAt b g 2 (Bin And (Reg RAX) (Imm 7));
  jop3 : PairedAt b g 3 (Cmp (Reg RAX) (Imm 0));
  jop4 : PairedAt b g 4 (JumpIf CNE (gElse g));
  jop5 : PairedAt b g 5 (Cmp (Reg R12) (Imm 8));
  jop6 : PairedAt b g 6 (JumpIf CB (gElse g));
  jop7 : PairedAt b g 7 (Mov64 (Reg RAX) (Imm 1152921504606846976));
  jop8 : PairedAt b g 8 (Cmp (Reg RAX) (RM (Reg R12)));
  jop9 : PairedAt b g 9 (JumpIf CB (gElse g));
  jop10 : PairedAt b g 10 (Mov64 (Reg RAX) (RM (Reg R12)));
  jop11 : PairedAt b g 11 (Shift Shl (Reg RAX) (CImm 1));
  jop12 : PairedAt b g 12 (Bin Add (Reg RAX) (Imm 2));
  jop13 : PairedAt b g 13 (Mov64 (Reg RCX) (Imm 0));
  jop14 : PairedAt b g 14 (Bin And (Reg RCX) (Imm 1));
  jop15 : PairedAt b g 15 (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gLen g)))));
  jop16 : PairedAt b g 16 (Cmp (Reg RAX) (RM (Reg RCX)));
  jop17 : PairedAt b g 17 (JumpIf CA (gElse g));
  jop18 : PairedAt b g 18 (Mov64 (Reg RCX) (Imm 0));
  jop19 : PairedAt b g 19 (Bin And (Reg RCX) (Imm 1));
  jop20 : PairedAt b g 20 (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gBase g)))));
  jop21 : PairedAt b g 21 (Mov64 (Reg RAX) (RM (Mem (slot RAX 0))));
  jop22 : PairedAt b g 22 (Cmp (Reg RAX) (Imm 0));
  jop23 : PairedAt b g 23 (JumpIf CNE (gElse g));
  jop24 : PairedAt b g 24 (Mov64 (Reg RAX) (Imm 0));
  jop25 : PairedAt b g 25 (Mov64 (Mem (slot RSP 32)) (RM (Reg RAX)));
  jop26 : PairedAt b g 26 (Mov64 (Reg RAX) (RM (Reg R12)));
  jop27 : PairedAt b g 27 (Bin Sub (Reg RAX) (Imm 8));
  jop28 : PairedAt b g 28 (Mov64 (Reg RDX) (RM (Reg RAX)));
  jop29 : PairedAt b g 29 (Mov64 (Reg RAX) (RM (Mem (slot RSP 32))));
  jop30 : PairedAt b g 30 (Mov64 (Reg RCX) (Imm 0));
  jop31 : PairedAt b g 31 (Bin And (Reg RCX) (Imm 1));
  jop32 : PairedAt b g 32 (Cmp (Reg RAX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gLen g)))));
  jop33 : PairedAt b g 33 (JumpIf CAE "ca_error");
  jop34 : PairedAt b g 34 (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gBase g)))));
  jop35 : PairedAt b g 35 (Mov64 (Mem (Addr RCX (Some (RAX,Sc8)) 0)) (RM (Reg RDX)));
  jop36 : PairedAt b g 36 (Jump (gDone g));
  jop37 : PairedAt b g 37 (Mov64 (Reg RSI) (Imm 0));
  paired_gskip : totalLabels b (gElse g) = groupPC b g 37;
  paired_gexit : totalLabels b (gDone g) = groupPC b g 37
}.

Lemma paired_group_step b g n Q d i op : PairedAt b g i op -> TotalImage b (dmem d) ->
  All (TotalPath b n Q)
    (interp (totalLabels b) (groupPC b g (Datatypes.S i)) op d
      (fun t => Done (State t (groupPC b g (Datatypes.S i)))) (fun a t => Done (State t a))) ->
  TotalPath b (Datatypes.S n) Q (State d (groupPC b g i)).
Proof.
  intros [w [Op Next]] Bytes Step. unfold groupPC in *.
  eapply (total_pair_step b _ _ d _ _ _ Op); [exact Bytes|]. now rewrite Next.
Qed.

Lemma paired_app_group b : PairedGroup b appGroup.
Proof.
  constructor.
  - exists 3%nat. exact (conj (checked_op (total_op_83 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_86 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_89 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_93 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_97 b) (total_local_dest b 97 6 (JumpIf CNE) ".Lca_presize_tables_21221E" 147 250 eq_refl eq_refl)) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_103 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_107 b) (total_local_dest b 107 6 (JumpIf CB) ".Lca_presize_tables_21221E" 137 250 eq_refl eq_refl)) eq_refl).
  - exists 10%nat. exact (conj (checked_op (total_op_113 b) (presize_limit_decode b (presizeOffset b 113))) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_123 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_126 b) (total_local_dest b 126 2 (JumpIf CB) ".Lca_presize_tables_21221E" 122 250 eq_refl eq_refl)) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_128 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_131 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_134 b) eq_refl) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_138 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_145 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_149 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_157 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_160 b) (total_local_dest b 160 2 (JumpIf CA) ".Lca_presize_tables_21221E" 88 250 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_162 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_169 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_173 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_178 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_181 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_185 b) (total_local_dest b 185 2 (JumpIf CNE) ".Lca_presize_tables_21221E" 63 250 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_187 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_194 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_199 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_202 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_206 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_209 b) eq_refl) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_214 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_221 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_225 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_233 b) (total_error_dest b 233 6 (-619085) (total_transfer b 233 6 (JumpIf CAE) "ca_error" (-619085) eq_refl))) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_239 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_244 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_248 b) (total_local_dest b 248 2 Jump ".Lca_presize_tables_21221X" 0 250 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_250 b) eq_refl) eq_refl).
  - reflexivity.
  - reflexivity.
Qed.
Lemma paired_lam_group b : PairedGroup b lamGroup.
Proof.
  constructor.
  - exists 3%nat. exact (conj (checked_op (total_op_336 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_339 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_342 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_346 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_350 b) (total_local_dest b 350 6 (JumpIf CNE) ".Lca_presize_tables_2221221E" 157 513 eq_refl eq_refl)) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_356 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_360 b) (total_local_dest b 360 6 (JumpIf CB) ".Lca_presize_tables_2221221E" 147 513 eq_refl eq_refl)) eq_refl).
  - exists 10%nat. exact (conj (checked_op (total_op_366 b) (presize_limit_decode b (presizeOffset b 366))) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_376 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_379 b) (total_local_dest b 379 6 (JumpIf CB) ".Lca_presize_tables_2221221E" 128 513 eq_refl eq_refl)) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_385 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_388 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_391 b) eq_refl) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_395 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_402 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_406 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_414 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_417 b) (total_local_dest b 417 2 (JumpIf CA) ".Lca_presize_tables_2221221E" 94 513 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_419 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_426 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_430 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_438 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_441 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_445 b) (total_local_dest b 445 2 (JumpIf CNE) ".Lca_presize_tables_2221221E" 66 513 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_447 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_454 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_459 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_462 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_466 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_469 b) eq_refl) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_474 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_481 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_485 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_493 b) (total_error_dest b 493 6 (-619345) (total_transfer b 493 6 (JumpIf CAE) "ca_error" (-619345) eq_refl))) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_499 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_507 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_511 b) (total_local_dest b 511 2 Jump ".Lca_presize_tables_2221221X" 0 513 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_513 b) eq_refl) eq_refl).
  - reflexivity.
  - reflexivity.
Qed.
Lemma paired_all_group b : PairedGroup b allGroup.
Proof.
  constructor.
  - exists 3%nat. exact (conj (checked_op (total_op_599 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_602 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_605 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_609 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_613 b) (total_local_dest b 613 6 (JumpIf CNE) ".Lca_presize_tables_222221221E" 157 776 eq_refl eq_refl)) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_619 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_623 b) (total_local_dest b 623 6 (JumpIf CB) ".Lca_presize_tables_222221221E" 147 776 eq_refl eq_refl)) eq_refl).
  - exists 10%nat. exact (conj (checked_op (total_op_629 b) (presize_limit_decode b (presizeOffset b 629))) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_639 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_642 b) (total_local_dest b 642 6 (JumpIf CB) ".Lca_presize_tables_222221221E" 128 776 eq_refl eq_refl)) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_648 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_651 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_654 b) eq_refl) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_658 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_665 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_669 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_677 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_680 b) (total_local_dest b 680 2 (JumpIf CA) ".Lca_presize_tables_222221221E" 94 776 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_682 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_689 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_693 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_701 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_704 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_708 b) (total_local_dest b 708 2 (JumpIf CNE) ".Lca_presize_tables_222221221E" 66 776 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_710 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_717 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_722 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_725 b) eq_refl) eq_refl).
  - exists 3%nat. exact (conj (checked_op (total_op_729 b) eq_refl) eq_refl).
  - exists 5%nat. exact (conj (checked_op (total_op_732 b) eq_refl) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_737 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_744 b) eq_refl) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_748 b) eq_refl) eq_refl).
  - exists 6%nat. exact (conj (checked_op (total_op_756 b) (total_error_dest b 756 6 (-619608) (total_transfer b 756 6 (JumpIf CAE) "ca_error" (-619608) eq_refl))) eq_refl).
  - exists 8%nat. exact (conj (checked_op (total_op_762 b) eq_refl) eq_refl).
  - exists 4%nat. exact (conj (checked_op (total_op_770 b) eq_refl) eq_refl).
  - exists 2%nat. exact (conj (checked_op (total_op_774 b) (total_local_dest b 774 2 Jump ".Lca_presize_tables_222221221X" 0 776 eq_refl eq_refl)) eq_refl).
  - exists 7%nat. exact (conj (checked_op (total_op_776 b) eq_refl) eq_refl).
  - reflexivity.
  - reflexivity.
Qed.
End X64PresizeNumericGroups.
