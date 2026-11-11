(** End-to-end successful execution of the actual nullary exact-table find
    template, through header reads, loop, abort-on-full and caller return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaFindModel AguaLArenaFindLoop AguaLArenaFindReady AguaLArenaFindReturns.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaFindModel AguaLArenaFindLoop AguaLArenaFindReady AguaLArenaFindReturns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindFunction.
Local Opaque U W nullaryProbe.
Theorem exact_find_body p fuel sa s r t : locals s 4=W 0 ->
  step p (exec p fuel) (exactFindBody sa) s=Ok (r,t) ->
  r=Returned (nullaryProbe sa (heap s) (locals s 0) (locals s 1)) /\ heap t=heap s /\
  nullaryProbe sa (heap s) (locals s 0) (locals s 1)<>[].
Proof.
  intros Counter Run; unfold exactFindBody in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (findHead sa) s) as [[sig mid]|err] eqn:Head; cbn [bind] in Run; [|discriminate].
  destruct (find_head_success p (exec p fuel) sa s sig mid Head)
    as [header [offset [generation [Header [Offset [Generation [Signal State]]]]]]].
  subst sig mid; cbn [step evalE bind] in Run.
  set (ready:=setLoc (headState s header offset generation) 7 (W 0)) in *.
  destruct (step p (exec p fuel) (exactFindLoop sa) ready) as [[sig last]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (LoopRun:exec p (Datatypes.S fuel) (exactFindLoop sa) ready=Ok (sig,last)) by exact Loop.
  destruct (exact_find_loop p (Datatypes.S fuel) sa ready sig last LoopRun) as [Memory [Normal|Return]].
  - destruct Normal as [Signal Model]; subst sig; cbn [step evalE bind] in Run; discriminate.
  - destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
    assert (Ready:exactProbeAt sa ready=nullaryProbe sa (heap s) (locals s 0) (locals s 1)).
    { apply find_ready; assumption. }
    split; [rewrite <-Ready,Model; reflexivity|split; [exact Memory|]].
    rewrite <-Ready,Model; apply find_loop_return with (p:=p) (fuel:=Datatypes.S fuel) (sa:=sa) (s:=ready) (t:=last); exact LoopRun.
Qed.
Theorem exact_find_invoke p name sa fuel s tier hash values t :
  lookup p name=Some (exactNullaryFind sa) ->
  invoke p (exec p fuel) name [tier;hash] s=Ok (values,t) ->
  values=nullaryProbe sa (heap s) tier hash /\ t=s /\ values<>[].
Proof.
  intros Lookup Run; apply invoke_body with (fd:=exactNullaryFind sa) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (exactFindBody sa) (State (heap s) (localsInit [tier;hash]))=Ok (r,last)) in Body.
  destruct (exact_find_body p fuel sa (State (heap s) (localsInit [tier;hash])) r last eq_refl Body)
    as [Signal [Memory Nonempty]].
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions exact_find_invoke.
End AguaLArenaFindFunction.
