(** Complete the literal install_step trace after install_step_go.
    Every call below is in the same execution, with the arguments
    evaluated by the caller. Missing return fields get L's default
    zero word. No shape or pool hypothesis is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLInstallStepPrefix
  AguaCheckerSourceProgram AguaCheckerInstallStepPrefix.
Import ListNotations X64Words AguaL AguaLStage AguaLInstallStepPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallStepSuffix.
Local Opaque AguaCheckerSourceProgram exec invoke U W X64Words.eqb.

Theorem execution fuel i v s values last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step" [i;v] s = Ok (values,last) ->
  exists k counts counted flushes flushed scratch opened results action replies done,
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_cnt" [] (State (heap s) (localsInit [i;v])) = Ok (counts,counted) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "flush_caches" [] (setLocs counted [2%nat] counts) = Ok (flushes,flushed) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_enter" [] (setLocs flushed [6%nat] flushes) = Ok (scratch,opened) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step_go" [i;v] (setLocs opened [6%nat] scratch) = Ok (results,action) /\
    locals last = locals s /\
    values = [hd (W 0) results] /\
    heap last = heap done /\
    ((X64Words.eqb (hd (W 0) (tl results)) (W 0) = true /\
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "is_none" [v;hd (W 0) results;hd (W 0) counts]
        (setLocs action [3%nat;4%nat;5%nat] results) = Ok (replies,done)) \/
     (X64Words.eqb (hd (W 0) (tl results)) (W 0) = false /\
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "is_some" [i;v;hd (W 0) results;hd (W 0) counts;hd (W 0) (tl (tl results))]
        (setLocs action [3%nat;4%nat;5%nat] results) = Ok (replies,done))).
Proof.
  intro Run.
  destruct (checker_install_step_prefix fuel i v s values last Run)
    as (k & counts & counted & flushes & flushed & scratch & opened & results & action &
        Fuel & Count & Flush & Scratch & Go).
  subst fuel.
  destruct (@invoke_body _ _ _ _ _ _ _ _ checker_install_step_lookup Run)
    as (sig & t & Body & Values & Final).
  rewrite exec_unroll in Body.
  cbn [stepFunction body stepBody step evalArgs evalE bind] in Body.
  rewrite Count in Body. cbn [step evalArgs evalE bind] in Body.
  rewrite Flush in Body. cbn [step evalArgs evalE bind] in Body.
  rewrite Scratch in Body. cbn [step evalArgs evalE bind] in Body.
  set (dispatch := setLocs opened [6%nat] scratch) in *.
  assert (Args : locals dispatch 0 = i /\ locals dispatch 1 = v /\
      locals dispatch 2 = hd (W 0) counts).
  { unfold dispatch. cbn [setLocs setLoc locals Nat.eqb].
    rewrite (@invoke_locals _ _ _ _ _ _ _ Scratch). cbn [setLocs setLoc locals Nat.eqb].
    rewrite (@invoke_locals _ _ _ _ _ _ _ Flush). cbn [setLocs setLoc locals Nat.eqb].
    rewrite (@invoke_locals _ _ _ _ _ _ _ Count). repeat split; reflexivity. }
  destruct Args as (Index & Visible & Tables).
  rewrite Index,Visible,Go in Body.
  cbn [step evalC evalCmp evalE bind] in Body.
  set (ready := setLocs action [3%nat;4%nat;5%nat] results) in *.
  assert (Fields :
      locals ready 0 = i /\ locals ready 1 = v /\ locals ready 2 = hd (W 0) counts /\
      locals ready 3 = hd (W 0) results /\ locals ready 4 = hd (W 0) (tl results) /\
      locals ready 5 = hd (W 0) (tl (tl results))).
  { unfold ready. cbn [setLocs setLoc locals Nat.eqb].
    rewrite (@invoke_locals _ _ _ _ _ _ _ Go), Index,Visible,Tables. repeat split; reflexivity. }
  destruct Fields as (Zero & One & Two & Three & Four & Five).
  rewrite Four in Body.
  destruct (X64Words.eqb (hd (W 0) (tl results)) (W 0)) eqn:Flag;
    cbn [step evalArgs evalE bind] in Body.
  - rewrite One,Three,Two in Body.
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "is_none" [v;hd (W 0) results;hd (W 0) counts] ready)
      as [[replies done]|err] eqn:NoneCall;
      cbn [step evalArgs evalE bind] in Body; [|discriminate].
    injection Body as Signal StateEq. subst sig t values last.
    exists k,counts,counted,flushes,flushed,scratch,opened,results,action,replies,done.
    split; [reflexivity|]. split; [exact Count|]. split; [exact Flush|].
    split; [exact Scratch|]. split; [exact Go|]. split; [reflexivity|]. split.
    + change ([locals done 3] = [hd (W 0) results]).
      now rewrite (@invoke_locals _ _ _ _ _ _ _ NoneCall), Three.
    + split; [reflexivity|]. left. exact (conj Flag NoneCall).
  - rewrite Zero,One,Three,Two,Five in Body.
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "is_some" [i;v;hd (W 0) results;hd (W 0) counts;hd (W 0) (tl (tl results))] ready)
      as [[replies done]|err] eqn:SomeCall;
      cbn [step evalArgs evalE bind] in Body; [|discriminate].
    injection Body as Signal StateEq. subst sig t values last.
    exists k,counts,counted,flushes,flushed,scratch,opened,results,action,replies,done.
    split; [reflexivity|]. split; [exact Count|]. split; [exact Flush|].
    split; [exact Scratch|]. split; [exact Go|]. split; [reflexivity|]. split.
    + change ([locals done 3] = [hd (W 0) results]).
      now rewrite (@invoke_locals _ _ _ _ _ _ _ SomeCall), Three.
    + split; [reflexivity|]. right. exact (conj Flag SomeCall).
Qed.

End AguaLInstallStepSuffix.
Print Assumptions AguaLInstallStepSuffix.execution.
