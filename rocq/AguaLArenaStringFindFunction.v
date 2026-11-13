(** End-to-end successful execution of the actual full-width string-name find
    template, through header reads, loop, abort-on-full and caller return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindModel AguaLArenaStringFindLoop AguaLArenaStringFindReady AguaLArenaStringFindReturns.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindModel AguaLArenaStringFindLoop AguaLArenaStringFindReady AguaLArenaStringFindReturns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringFindFunction.
Local Opaque U W stringFindProbe.
Theorem string_find_body p matchName eqName fuel s r t : lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> locals s 4=W 0 ->
  step p (exec p fuel) (stringFindCanonical matchName) s=Ok (r,t) ->
  r=Returned (stringFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1)) /\ heap t=heap s /\
  stringFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1)<>[].
Proof.
  intros Eq Lookup Counter Run; unfold stringFindCanonical in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (findHead 36) s) as [[sig mid]|err] eqn:Head; cbn [bind] in Run; [|discriminate].
  destruct (find_head_success p (exec p fuel) 36 s sig mid Head)
    as [header [offset [generation [Header [Offset [Generation [Signal State]]]]]]].
  subst sig mid; cbn [step evalE bind] in Run.
  assert (Hash:locals (headState s header offset generation) 1=locals s 1) by reflexivity.
  rewrite Hash in Run.
  set (ready:=setLoc (headState s header offset generation) 7 (locals s 1)) in *.
  destruct (step p (exec p fuel) (stringFindLoop matchName) ready) as [[sig last]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (LoopRun:exec p (Datatypes.S fuel) (stringFindLoop matchName) ready=Ok (sig,last)) by exact Loop.
  destruct (string_find_loop p matchName eqName (Datatypes.S fuel) ready sig last Eq Lookup LoopRun) as [Memory [Normal|Return]].
  - destruct Normal as [Signal Model]; subst sig; cbn [step evalE bind] in Run; discriminate.
  - destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
    assert (Ready:stringProbeAt ready=stringFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1)).
    { apply string_find_ready; assumption. }
    split; [rewrite <-Ready,Model; reflexivity|split; [exact Memory|]].
    rewrite <-Ready,Model; apply string_find_loop_return with (p:=p) (name:=matchName) (eqName:=eqName) (fuel:=Datatypes.S fuel) (s:=ready) (t:=last); assumption.
Qed.
Print Assumptions string_find_body.
End AguaLArenaStringFindFunction.
