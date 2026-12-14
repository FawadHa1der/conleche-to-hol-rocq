(** One specification for the three guarded table writes. Branch
    displacements and SIB widths differ. The instruction index in each
    group is translated to its proved byte offset, including fallthrough. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64PresizeBytes X64PresizeBodyBytes
  X64PresizeOps AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64PresizeBytes X64PresizeBodyBytes
  X64PresizeOps AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeGroups.

Record group := Group { gArray : nat; gLen : Z; gBase : Z;
                        gElse : string; gDone : string; positions : list nat }.
Definition appGroup :=
  Group 5 1560 96
    ".Lca_presize_tables_21221E" ".Lca_presize_tables_21221X"
    ([83;86;89;93;97;103;107;113;123;126;128;131;134;
      138;145;149;157;160;162;169;173;178;181;185;187;194;
      199;202;206;209;214;221;225;233;239;244;248;250;257]%nat).
Definition lamGroup :=
  Group 28 1920 456
    ".Lca_presize_tables_2221221E" ".Lca_presize_tables_2221221X"
    ([336;339;342;346;350;356;360;366;376;379;385;388;391;
      395;402;406;414;417;419;426;430;438;441;445;447;454;
      459;462;466;469;474;481;485;493;499;507;511;513;520]%nat).
Definition allGroup :=
  Group 30 1952 488
    ".Lca_presize_tables_222221221E" ".Lca_presize_tables_222221221X"
    ([599;602;605;609;613;619;623;629;639;642;648;651;654;
      658;665;669;677;680;682;689;693;701;704;708;710;717;
      722;725;729;732;737;744;748;756;762;770;774;776;783]%nat).

Definition pos g i := List.nth i (positions g) 0%nat.
Definition groupPC b g i := presizeOffset b (pos g i).
Definition AtOp b g i op :=
  exists w, TotalEncoding b (pos g i) w op /\
    (pos g i + w = pos g (Datatypes.S i))%nat.

Record GroupOps b g : Prop := {
  gop0 : AtOp b g 0 (Mov64 (Reg R12) (RM (Reg RBX)));
  gop1 : AtOp b g 1 (Mov64 (Reg RAX) (RM (Reg R12)));
  gop2 : AtOp b g 2 (Bin And (Reg RAX) (Imm 7));
  gop3 : AtOp b g 3 (Cmp (Reg RAX) (Imm 0));
  gop4 : AtOp b g 4 (JumpIf CNE (gElse g));
  gop5 : AtOp b g 5 (Cmp (Reg R12) (Imm 8));
  gop6 : AtOp b g 6 (JumpIf CB (gElse g));
  gop7 : AtOp b g 7 (Mov64 (Reg RAX) (Imm 1152921504606846976));
  gop8 : AtOp b g 8 (Cmp (Reg RAX) (RM (Reg R12)));
  gop9 : AtOp b g 9 (JumpIf CB (gElse g));
  gop10 : AtOp b g 10 (Mov64 (Reg RAX) (RM (Reg R12)));
  gop11 : AtOp b g 11 (Shift Shl (Reg RAX) (CImm 1));
  gop12 : AtOp b g 12 (Bin Add (Reg RAX) (Imm 2));
  gop13 : AtOp b g 13 (Mov64 (Reg RCX) (Imm 0));
  gop14 : AtOp b g 14 (Bin And (Reg RCX) (Imm 1));
  gop15 : AtOp b g 15 (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gLen g)))));
  gop16 : AtOp b g 16 (Cmp (Reg RAX) (RM (Reg RCX)));
  gop17 : AtOp b g 17 (JumpIf CA (gElse g));
  gop18 : AtOp b g 18 (Mov64 (Reg RCX) (Imm 0));
  gop19 : AtOp b g 19 (Bin And (Reg RCX) (Imm 1));
  gop20 : AtOp b g 20 (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gBase g)))));
  gop21 : AtOp b g 21 (Mov64 (Reg RAX) (RM (Mem (slot RAX 0))));
  gop22 : AtOp b g 22 (Cmp (Reg RAX) (Imm 0));
  gop23 : AtOp b g 23 (JumpIf CNE (gElse g));
  gop24 : AtOp b g 24 (Mov64 (Reg RAX) (Imm 0));
  gop25 : AtOp b g 25 (Mov64 (Mem (slot RSP 32)) (RM (Reg RAX)));
  gop26 : AtOp b g 26 (Mov64 (Reg RAX) (RM (Reg R12)));
  gop27 : AtOp b g 27 (Bin Sub (Reg RAX) (Imm 8));
  gop28 : AtOp b g 28 (Mov64 (Reg RDX) (RM (Reg RAX)));
  gop29 : AtOp b g 29 (Mov64 (Reg RAX) (RM (Mem (slot RSP 32))));
  gop30 : AtOp b g 30 (Mov64 (Reg RCX) (Imm 0));
  gop31 : AtOp b g 31 (Bin And (Reg RCX) (Imm 1));
  gop32 : AtOp b g 32 (Cmp (Reg RAX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gLen g)))));
  gop33 : AtOp b g 33 (JumpIf CAE "ca_error");
  gop34 : AtOp b g 34 (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) (gBase g)))));
  gop35 : AtOp b g 35 (Mov64 (Mem (Addr RCX (Some (RAX,Sc8)) 0)) (RM (Reg RDX)));
  gop36 : AtOp b g 36 (Jump (gDone g));
  gop37 : AtOp b g 37 (Mov64 (Reg RSI) (Imm 0));
  gskip : totalLabels b (gElse g) = groupPC b g 37;
  gexit : totalLabels b (gDone g) = groupPC b g 37
}.

Lemma group_step b g n Q d i op : AtOp b g i op -> TotalImage b (dmem d) ->
  All (totalRun b n Q)
    (interp (totalLabels b) (groupPC b g (Datatypes.S i)) op d
      (fun t => Done (State t (groupPC b g (Datatypes.S i)))) (fun a t => Done (State t a))) ->
  totalRun b (Datatypes.S n) Q (State d (groupPC b g i)).
Proof.
  intros [w [Op Next]] Bytes Step. unfold groupPC in *.
  eapply (total_step b _ _ d _ _ _ Op); [exact Bytes|]. now rewrite Next.
Qed.

Record Unchanged d t : Prop := {
  same_mem : dmem t = dmem d;
  same_vec : zmms t = zmms d;
  same_sp : regs t RSP = regs d RSP;
  same_fuel : regs t R14 = regs d R14;
  same_table : regs t R15 = regs d R15
}.

Lemma unchanged_trans d t u : Unchanged d t -> Unchanged t u -> Unchanged d u.
Proof.
  intros [M V P F T] [M' V' P' F' T']. constructor; congruence.
Qed.

Lemma app_group b : GroupOps b appGroup.
Proof.
  constructor.
  - exists 3%nat. exact (conj (total_op_83 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_86 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_89 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_93 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_97 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_103 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_107 b) eq_refl).
  - exists 10%nat. exact (conj (total_op_113 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_123 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_126 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_128 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_131 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_134 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_138 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_145 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_149 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_157 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_160 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_162 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_169 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_173 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_178 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_181 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_185 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_187 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_194 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_199 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_202 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_206 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_209 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_214 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_221 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_225 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_233 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_239 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_244 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_248 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_250 b) eq_refl).
  - reflexivity.
  - reflexivity.
Qed.
Lemma lam_group b : GroupOps b lamGroup.
Proof.
  constructor.
  - exists 3%nat. exact (conj (total_op_336 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_339 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_342 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_346 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_350 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_356 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_360 b) eq_refl).
  - exists 10%nat. exact (conj (total_op_366 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_376 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_379 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_385 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_388 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_391 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_395 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_402 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_406 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_414 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_417 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_419 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_426 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_430 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_438 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_441 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_445 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_447 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_454 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_459 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_462 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_466 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_469 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_474 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_481 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_485 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_493 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_499 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_507 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_511 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_513 b) eq_refl).
  - reflexivity.
  - reflexivity.
Qed.
Lemma all_group b : GroupOps b allGroup.
Proof.
  constructor.
  - exists 3%nat. exact (conj (total_op_599 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_602 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_605 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_609 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_613 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_619 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_623 b) eq_refl).
  - exists 10%nat. exact (conj (total_op_629 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_639 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_642 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_648 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_651 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_654 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_658 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_665 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_669 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_677 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_680 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_682 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_689 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_693 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_701 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_704 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_708 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_710 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_717 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_722 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_725 b) eq_refl).
  - exists 3%nat. exact (conj (total_op_729 b) eq_refl).
  - exists 5%nat. exact (conj (total_op_732 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_737 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_744 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_748 b) eq_refl).
  - exists 6%nat. exact (conj (total_op_756 b) eq_refl).
  - exists 8%nat. exact (conj (total_op_762 b) eq_refl).
  - exists 4%nat. exact (conj (total_op_770 b) eq_refl).
  - exists 2%nat. exact (conj (total_op_774 b) eq_refl).
  - exists 7%nat. exact (conj (total_op_776 b) eq_refl).
  - reflexivity.
  - reflexivity.
Qed.
End X64PresizeGroups.
Print Assumptions X64PresizeGroups.app_group.
Print Assumptions X64PresizeGroups.lam_group.
Print Assumptions X64PresizeGroups.all_group.
