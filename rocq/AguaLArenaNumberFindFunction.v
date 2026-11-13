(** End-to-end successful execution of the actual full-width numeric-name find
    template, through header reads, loop, abort-on-full and caller return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaNumberFindCode AguaLArenaNumberFindModel AguaLArenaNumberFindLoop AguaLArenaNumberFindReady AguaLArenaNumberFindReturns.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaNumberFindCode AguaLArenaNumberFindModel AguaLArenaNumberFindLoop AguaLArenaNumberFindReady AguaLArenaNumberFindReturns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberFindFunction.
Local Opaque U W numberFindProbe.
Theorem number_find_body p fuel s r t : locals s 4=W 0 ->
  step p (exec p fuel) (numberFindCanonical) s=Ok (r,t) ->
  r=Returned (numberFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1)) /\ heap t=heap s /\
  numberFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1)<>[].
Proof.
  intros Counter Run; unfold numberFindCanonical in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (findHead 38) s) as [[sig mid]|err] eqn:Head; cbn [bind] in Run; [|discriminate].
  destruct (find_head_success p (exec p fuel) 38 s sig mid Head)
    as [header [offset [generation [Header [Offset [Generation [Signal State]]]]]]].
  subst sig mid; cbn [step evalE bind] in Run.
  assert (Hash:locals (headState s header offset generation) 1=locals s 1) by reflexivity.
  rewrite Hash in Run.
  set (ready:=setLoc (headState s header offset generation) 7 (locals s 1)) in *.
  destruct (step p (exec p fuel) (numberFindLoop) ready) as [[sig last]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (LoopRun:exec p (Datatypes.S fuel) (numberFindLoop) ready=Ok (sig,last)) by exact Loop.
  destruct (number_find_loop p (Datatypes.S fuel) ready sig last LoopRun) as [Memory [Normal|Return]].
  - destruct Normal as [Signal Model]; subst sig; cbn [step evalE bind] in Run; discriminate.
  - destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
    assert (Ready:numberProbeAt ready=numberFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1)).
    { apply number_find_ready; assumption. }
    split; [rewrite <-Ready,Model; reflexivity|split; [exact Memory|]].
    rewrite <-Ready,Model; apply number_find_loop_return with (p:=p) (fuel:=Datatypes.S fuel) (s:=ready) (t:=last); exact LoopRun.
Qed.
Print Assumptions number_find_body.
End AguaLArenaNumberFindFunction.
