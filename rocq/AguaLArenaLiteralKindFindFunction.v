(** End-to-end successful execution of the actual full-width literal find
    template, through header reads, loop, abort-on-full and caller return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindModel AguaLArenaLiteralKindFindLoop AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindReturns.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindCode AguaLArenaFindHead
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindModel AguaLArenaLiteralKindFindLoop AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindReturns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindFunction.
Local Opaque U W literalKindFindProbe.
Theorem literal_kind_find_body kind p matchName eqName fuel s r t : lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactLiteralMatch kind eqName) -> locals s 4=W 0 ->
  step p (exec p fuel) (literalFindCanonical matchName) s=Ok (r,t) ->
  r=Returned (literalKindFindProbe kind (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1)) /\ heap t=heap s /\
  literalKindFindProbe kind (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1)<>[].
Proof.
  intros Eq Lookup Counter Run; unfold literalFindCanonical in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (findHead 3) s) as [[sig mid]|err] eqn:Head; cbn [bind] in Run; [|discriminate].
  destruct (find_head_success p (exec p fuel) 3 s sig mid Head)
    as [header [offset [generation [Header [Offset [Generation [Signal State]]]]]]].
  subst sig mid; cbn [step evalE bind] in Run.
  assert (Hash:locals (headState s header offset generation) 1=locals s 1) by reflexivity.
  rewrite Hash in Run.
  set (ready:=setLoc (headState s header offset generation) 7 (locals s 1)) in *.
  destruct (step p (exec p fuel) (literalFindLoop matchName) ready) as [[sig last]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (LoopRun:exec p (Datatypes.S fuel) (literalFindLoop matchName) ready=Ok (sig,last)) by exact Loop.
  destruct (literal_kind_find_loop kind p matchName eqName (Datatypes.S fuel) ready sig last Eq Lookup LoopRun) as [Memory [Normal|Return]].
  - destruct Normal as [Signal Model]; subst sig; cbn [step evalE bind] in Run; discriminate.
  - destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
    assert (Ready:literalKindProbeAt kind ready=literalKindFindProbe kind (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1)).
    { apply(literal_kind_find_ready kind); assumption. }
    split; [rewrite <-Ready,Model; reflexivity|split; [exact Memory|]].
    rewrite <-Ready,Model; apply literal_kind_find_loop_return with(kind:=kind) (p:=p) (name:=matchName) (eqName:=eqName) (fuel:=Datatypes.S fuel) (s:=ready) (t:=last); assumption.
Qed.
Print Assumptions literal_kind_find_body.
End AguaLArenaLiteralKindFindFunction.
