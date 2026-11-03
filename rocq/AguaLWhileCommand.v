(** Actual compileS While layout and condition/body control composition.
    Body contracts are explicit induction premises; a whole-command state
    invariant is still required to discharge them. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64Ownership X64BranchHoare X64BranchOwnership X64ExitHoare X64WhileHoare
  AguaL AguaLBce AguaLGenErrorContract AguaLCompileCond AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLConditionCommand
  AguaLCompilerFuel AguaLFuelCommand.
Import ListNotations X64Words X64 X64Layout X64Hoare X64Ownership X64BranchHoare X64BranchOwnership X64ExitHoare X64WhileHoare
  AguaLBce AguaLGenErrorContract AguaLCompileCond AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLConditionCommand
  AguaLCompilerFuel AguaLFuelCommand.
Set Implicit Arguments.
Module AguaLWhileCommand.
Definition loopHeadContext c body := withFacts c (headF (boundsFacts c) body).
Definition loopBodyContext c path condition body := withBreakFacts c (label c path "X"%string)
  (option_map (fun f=>condAll f condition true) (headF (boundsFacts c) body)).
Definition loopCondition c path condition body := compileCondition (loopHeadContext c body) (child path 3) condition false (label c path "X"%string).
Definition loopBody c path condition body := compileS (loopBodyContext c path condition body) (child path 6) body.
Lemma compile_while_layout c path condition body : compileS c path (AguaL.While condition body)=
  whileCode (loopCondition c path condition body) (loopBody c path condition body) AguaLCompileValues.burnFuel
    (label c path "H"%string) (label c path "X"%string).
Proof. reflexivity. Qed.
Definition LoopConditionResult c body condition d mid :=
  ConditionFrame (loopHeadContext c body) d condition mid /\ Keeps d mid.
Lemma loop_condition_correct c w l d path condition body value budget : AguaL.evalC condition l=AguaL.Ok value ->
  ConditionPre (loopHeadContext c body) w l d condition budget ->
  BranchTriple (loopCondition c path condition body) (label c path "X"%string) (negb value)
    (fun t=>t=d) (LoopConditionResult c body condition d).
Proof.
  intros Eval P; replace (negb value) with (Bool.eqb value false) by (destruct value; reflexivity).
  unfold LoopConditionResult,loopCondition; eapply branch_keeps with (P:=fun t=>t=d);
    [reflexivity|eapply compileCondition_correct; [exact Eval|exact P]].
Qed.
Theorem compile_while_false c w l d path condition body budget : AguaL.evalC condition l=AguaL.Ok false ->
  ConditionPre (loopHeadContext c body) w l d condition budget ->
  Triple (compileS c path (AguaL.While condition body)) (fun t=>t=d) (LoopConditionResult c body condition d).
Proof. intros Eval P; rewrite compile_while_layout; apply while_false; exact (@loop_condition_correct c w l d path condition body false budget Eval P). Qed.
Theorem compile_while_condition_error c w l d path condition body err budget : AguaL.evalC condition l=AguaL.Error err ->
  ConditionPre (loopHeadContext c body) w l d condition budget -> Analysis (genContext (loopHeadContext c body)) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.While condition body)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Eval P Analysis; destruct (@compileCondition_error (loopHeadContext c body) w l d (child path 3) condition err false
    (label c path "X"%string) budget Eval P Analysis) as [Err Exit].
  split; [exact Err|rewrite compile_while_layout; apply while_condition_exit; exact Exit].
Qed.
Theorem compile_while_body_exit c w l d path condition body budget target R : AguaL.evalC condition l=AguaL.Ok true ->
  ConditionPre (loopHeadContext c body) w l d condition budget ->
  (forall mid,LoopConditionResult c body condition d mid ->
    BranchTriple (loopBody c path condition body) target true (fun t=>t=mid) R) ->
  BranchTriple (compileS c path (AguaL.While condition body)) target true (fun t=>t=d) R.
Proof.
  intros Eval P Body; rewrite compile_while_layout; eapply while_body_exit;
    [exact (@loop_condition_correct c w l d path condition body true budget Eval P)|].
  intros p h k mid K Code Pre Next; eapply Body; [exact Pre|exact Code|reflexivity|exact Next].
Qed.
Theorem compile_while_break c w l d path condition body budget R : AguaL.evalC condition l=AguaL.Ok true ->
  ConditionPre (loopHeadContext c body) w l d condition budget ->
  (forall mid,LoopConditionResult c body condition d mid ->
    BranchTriple (loopBody c path condition body) (label c path "X"%string) true (fun t=>t=mid) R) ->
  Triple (compileS c path (AguaL.While condition body)) (fun t=>t=d) R.
Proof.
  intros Eval P Body; rewrite compile_while_layout; eapply while_body_break;
    [exact (@loop_condition_correct c w l d path condition body true budget Eval P)|].
  intros p h k mid K Code Pre Next; eapply Body; [exact Pre|exact Code|reflexivity|exact Next].
Qed.
Theorem compile_while_exhausted c w l d path condition body budget R : AguaL.evalC condition l=AguaL.Ok true ->
  ConditionPre (loopHeadContext c body) w l d condition budget ->
  (forall mid,LoopConditionResult c body condition d mid -> Triple (loopBody c path condition body) (fun t=>t=mid) R) ->
  (forall t,R t -> U (regs t R14)=0%Z) ->
  Exits (compileS c path (AguaL.While condition body)) "ca_exhausted"%string (fun t=>t=d).
Proof.
  intros Eval P Body Empty; rewrite compile_while_layout; eapply while_fuel_exit;
    [exact (@loop_condition_correct c w l d path condition body true budget Eval P)| |].
  - intros p h k mid K Code Pre Next; eapply Body; [exact Pre|exact Code|reflexivity|exact Next].
  - intros p h k db K Code Pre Next; eapply burnFuel_zero; [apply Empty,Pre|exact Code|reflexivity|exact Next].
Qed.
Theorem compile_while_iteration p (h:Host p) k c w l d path condition body budget R K :
  Segment p k (compileS c path (AguaL.While condition body)) ->
  AguaL.evalC condition l=AguaL.Ok true -> ConditionPre (loopHeadContext c body) w l d condition budget ->
  (forall mid,LoopConditionResult c body condition d mid -> Triple (loopBody c path condition body) (fun t=>t=mid) R) ->
  (forall t,R t -> (0<U (regs t R14))%Z) ->
  (forall t,R t -> Eventually (hostExecutable h) K (State (burned t) (addrOf h k))) ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros Code Eval P Body Fuel Again; rewrite compile_while_layout in Code.
  eapply while_iteration with (P:=fun t=>t=d) (Q:=LoopConditionResult c body condition d) (R:=R)
    (T:=fun t=>exists db,R db /\ t=burned db); [exact Code| | | |reflexivity|].
  - exact (@loop_condition_correct c w l d path condition body true budget Eval P).
  - intros pp hh kk mid KK C Pre Next; eapply Body; [exact Pre|exact C|reflexivity|exact Next].
  - intros pp hh kk db KK C Pre Next; eapply burnFuel_positive; [apply Fuel,Pre|exact C|reflexivity|].
    intros t E; apply Next; exists db; auto.
  - intros t [db [Rb ->]]; apply Again,Rb.
Qed.
Print Assumptions compile_while_iteration.
Print Assumptions compile_while_exhausted.
End AguaLWhileCommand.
