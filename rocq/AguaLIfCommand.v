(** Composition of the exact general if/else lowering. Branch contracts are
    the induction hypotheses for the selected command, under its computed
    bounds facts; all branch and label control flow is discharged here. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Ownership X64Hoare X64BranchHoare X64BranchOwnership X64ExitHoare X64IfHoare
  AguaL AguaLBce AguaLGenErrorContract AguaLCompileCond AguaLCompileContext AguaLCompileStmt AguaLConditionCommand.
Import ListNotations X64Words X64 X64Parse X64Ownership X64Hoare X64BranchHoare X64BranchOwnership X64ExitHoare X64IfHoare
  AguaLBce AguaLGenErrorContract AguaLCompileCond AguaLCompileContext AguaLCompileStmt AguaLConditionCommand.
Set Implicit Arguments.
Module AguaLIfCommand.
Definition specialAbortIte c yes no := match yes,no with AguaL.Stop (AguaL.Const k),AguaL.Skip=>
  if eqb k (W 0%Z) then true else rbxFree c|_,_=>false end.
Definition branchContext c condition value := withFacts c (option_map (fun f=>condAll f condition value) (boundsFacts c)).
Definition generalIte c path condition yes no := ifCode
  (compileCondition c (child path 3) condition false (label c path "E"%string))
  (compileS (branchContext c condition true) (child path 4) yes)
  (compileS (branchContext c condition false) (child path 5) no) (label c path "E"%string) (label c path "X"%string).
Lemma compile_ite_general c path condition yes no : specialAbortIte c yes no=false ->
  compileS c path (AguaL.Ite condition yes no)=generalIte c path condition yes no.
Proof.
  destruct yes; try (intros; reflexivity).
  destruct e; try (intros; reflexivity).
  destruct no; try (intros; reflexivity).
  unfold specialAbortIte; destruct (eqb w (W 0%Z)) eqn:Zero; [discriminate|].
  intro Free; cbn [compileS]; rewrite Zero,Free; unfold generalIte,ifCode,branchContext; cbn [compileS]; rewrite Zero; reflexivity.
Qed.
Theorem compile_ite_composes c w l d path condition yes no value budget target take R :
  specialAbortIte c yes no=false -> AguaL.evalC condition l=AguaL.Ok value -> ConditionPre c w l d condition budget ->
  (forall mid,ConditionFrame c d condition mid -> Keeps d mid ->
    BranchTriple (if value then compileS (branchContext c condition true) (child path 4) yes
      else compileS (branchContext c condition false) (child path 5) no) target take (fun t=>t=mid) R) ->
  BranchTriple (compileS c path (AguaL.Ite condition yes no)) target take (fun t=>t=d) R.
Proof.
  intros General Eval P Body; rewrite (@compile_ite_general c path condition yes no General); unfold generalIte.
  eapply if_branch with (Q:=fun mid=>ConditionFrame c d condition mid /\ Keeps d mid).
  - replace (negb value) with (Bool.eqb value false) by (destruct value; reflexivity).
    eapply branch_keeps with (P:=fun t=>t=d); [reflexivity|eapply compileCondition_correct; [exact Eval|exact P]].
  - intros p h k mid K Code [F Keep] Next; eapply Body; [exact F|exact Keep|exact Code|reflexivity|exact Next].
Qed.
Theorem compile_ite_general_error c w l d path condition yes no err budget :
  specialAbortIte c yes no=false -> AguaL.evalC condition l=AguaL.Error err -> ConditionPre c w l d condition budget ->
  Analysis (genContext c) l -> err=AguaL.OutOfBounds /\
  Exits (compileS c path (AguaL.Ite condition yes no)) "ca_error"%string (fun t=>t=d).
Proof.
  intros General Eval P Analysis.
  destruct (@compileCondition_error c w l d (child path 3) condition err false (label c path "E"%string) budget Eval P Analysis) as [Err Exit].
  split; [exact Err|rewrite (@compile_ite_general c path condition yes no General); unfold generalIte,ifCode; apply exits_suffix; exact Exit].
Qed.
Print Assumptions compile_ite_composes.
End AguaLIfCommand.
