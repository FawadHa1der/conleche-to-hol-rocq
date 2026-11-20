(** End-to-end successful execution of the actual full-width let/projection find
    template, through header reads, loop, abort-on-full and caller return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaTripleFindCode AguaLArenaTripleFindModel AguaLArenaTripleFindLoop AguaLArenaTripleFindReady AguaLArenaTripleFindReturns AguaLArenaTripleExprLayout.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaTripleFindCode AguaLArenaTripleFindModel AguaLArenaTripleFindLoop AguaLArenaTripleFindReady AguaLArenaTripleFindReturns AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleFindFunction.
Local Opaque U W tripleMatch.
Local Opaque U W tripleFindProbe.
Theorem triple_find_body kind p fuel s r t : locals s 4=W 0 ->
  step p (exec p fuel) ((tripleFindCanonical kind)) s=Ok (r,t) ->
  r=Returned ((tripleFindProbe kind) (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1)) /\ heap t=heap s /\
  (tripleFindProbe kind) (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1)<>[].
Proof.
  intros Counter Run; unfold tripleFindCanonical in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (findHead (tripleSlotArray kind)) s) as [[sig mid]|err] eqn:Head; cbn [bind] in Run; [|discriminate].
  destruct (find_head_success p (exec p fuel) (tripleSlotArray kind) s sig mid Head)
    as [header [offset [generation [Header [Offset [Generation [Signal State]]]]]]].
  subst sig mid; cbn [step evalE bind] in Run.
  assert (Hash:locals (headState s header offset generation) 1=locals s 1) by reflexivity.
  rewrite Hash in Run.
  set (ready:=setLoc (headState s header offset generation) 7 (locals s 1)) in *.
  destruct (step p (exec p fuel) ((tripleFindLoop kind)) ready) as [[sig last]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (LoopRun:exec p (Datatypes.S fuel) ((tripleFindLoop kind)) ready=Ok (sig,last)) by exact Loop.
  destruct (triple_find_loop kind p (Datatypes.S fuel) ready sig last LoopRun) as [Memory [Normal|Return]].
  - destruct Normal as [Signal Model]; subst sig; cbn [step evalE bind] in Run; discriminate.
  - destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
    assert (Ready:(tripleProbeAt kind) ready=(tripleFindProbe kind) (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1)).
    { apply (triple_find_ready kind); assumption. }
    split; [rewrite <-Ready,Model; reflexivity|split; [exact Memory|]].
    rewrite <-Ready,Model; apply (triple_find_loop_return kind) with (p:=p) (fuel:=Datatypes.S fuel) (s:=ready) (t:=last); exact LoopRun.
Qed.
Print Assumptions triple_find_body.
End AguaLArenaTripleFindFunction.
