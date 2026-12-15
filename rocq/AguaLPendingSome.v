(** The original is_some branch. The position is the input fold index and
    the visibility is the old environment bound. The value-group pointer
    comes from promote_vg, before promote_new and scratch_drop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLPendingAppendCall AguaLPendingAppend AguaCheckerSourceProgram
  AguaCheckerSourcePart026.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLPendingAppend.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSome.

Lemma some_lookup :
  lookup AguaCheckerSourceProgram "is_some" = Some AguaCheckerSourceFn0863.
Proof. reflexivity. Qed.

Definition afterGrowth m i v next nt g :=
  let s := setLoc (State m (localsInit [i;v;next;nt;g])) 5 (W 0) in
  if U v <=? U next then setLoc s 5 (sub next v) else s.
Definition growth v next := if U v <=? U next then sub next v else W 0.

Definition suffix :=
  Seq (Call [6%nat] "tbl_grown" [Var 3])
  (Seq (Call [8%nat] "promote_vg" [Var 4; Var 2])
  (Seq (Call [7%nat] "pend_push" [Var 8; Var 0; Var 1])
  (Seq (Call [7%nat] "promote_new" [Var 5; Var 6; Var 2; Const (W 0)])
  (Seq (Call [7%nat] "scratch_drop" []) (Return [Const (W 0)]))))).

Local Opaque AguaCheckerSourceProgram U W sub invoke.

Lemma prefix p k m i v next nt g :
  step p k (body AguaCheckerSourceFn0863) (State m (localsInit [i;v;next;nt;g])) =
  step p k suffix (afterGrowth m i v next nt g).
Proof.
  unfold afterGrowth.
  cbn [AguaCheckerSourceFn0863 body step bind evalC evalE evalCmp evalBin
       locals setLoc Nat.eqb localsInit nth].
  destruct (U v <=? U next); reflexivity.
Qed.

Definition Trace fuel i v next nt g initial final :=
  exists k tables grown pointers promoted pushed copiedValues copied droppedValues dropped,
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_grown" [nt] (afterGrowth initial i v next nt g) = Ok (tables,grown) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "promote_vg" [g;next] (setLocs grown [6%nat] tables) = Ok (pointers,promoted) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "pend_push" [hd (W 0) pointers;i;v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) /\
    heap pushed = pendPushMem (heap promoted) (hd (W 0) pointers) i v /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "promote_new" [growth v next;hd (W 0) tables;next;W 0]
      (setLocs pushed [7%nat] [W 0]) = Ok (copiedValues,copied) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_drop" [] (setLocs copied [7%nat] copiedValues) = Ok (droppedValues,dropped) /\
    final = heap dropped.

Theorem execution fuel i v next nt g s vs last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (vs,last) ->
  vs = [W 0] /\ locals last = locals s /\ Trace fuel i v next nt g (heap s) (heap last).
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ some_lookup Call)
    as (sig & t & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll, prefix in Body.
  set (entry := afterGrowth (heap s) i v next nt g) in *.
  assert (Parameters : locals entry 3 = nt /\ locals entry 4 = g /\
    locals entry 2 = next /\ locals entry 0 = i /\ locals entry 1 = v /\
    locals entry 5 = growth v next).
  { unfold entry, afterGrowth, growth. destruct (U v <=? U next); repeat split; reflexivity. }
  destruct Parameters as (Three & Four & Two & Zero & One & Five).
  cbn [suffix step evalArgs evalE bind] in Body. rewrite Three in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_grown" [nt] entry) as [[tables grown]|err] eqn:Table;
    cbn [step evalArgs evalE bind] in Body; [|discriminate].
  pose proof (@invoke_locals _ _ _ _ _ _ _ Table) as TableFrame.
  set (ready := setLocs grown [6%nat] tables) in *.
  assert (Old : locals ready 4 = g).
  { change (locals grown 4 = g). rewrite TableFrame. exact Four. }
  assert (View : locals ready 2 = next).
  { change (locals grown 2 = next). rewrite TableFrame. exact Two. }
  rewrite Old, View in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "promote_vg" [g;next] ready) as [[pointers promoted]|err] eqn:Promote;
    cbn [step evalArgs evalE bind] in Body; [|discriminate].
  pose proof (@invoke_locals _ _ _ _ _ _ _ Promote) as PromoteFrame.
  set (beforePush := setLocs promoted [8%nat] pointers) in *.
  assert (Pointer : locals beforePush 8 = hd (W 0) pointers) by reflexivity.
  assert (Index : locals beforePush 0 = i).
  { change (locals promoted 0 = i). rewrite PromoteFrame. change (locals grown 0 = i).
    rewrite TableFrame. exact Zero. }
  assert (Visible : locals beforePush 1 = v).
  { change (locals promoted 1 = v). rewrite PromoteFrame. change (locals grown 1 = v).
    rewrite TableFrame. exact One. }
  rewrite Pointer, Index, Visible in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "pend_push" [hd (W 0) pointers;i;v] beforePush) as [[written pushed]|err] eqn:Push;
    cbn [step evalArgs evalE bind] in Body; [|discriminate].
  destruct (AguaLPendingAppendCall.push_call _ _ _ _ _ _ _ Push)
    as (Written & PushFrame & Memory & _). subst written.
  set (beforeCopy := setLocs pushed [7%nat] [W 0]) in *.
  assert (Delta : locals beforeCopy 5 = growth v next).
  { change (locals pushed 5 = growth v next). rewrite PushFrame.
    change (locals promoted 5 = growth v next). rewrite PromoteFrame.
    change (locals grown 5 = growth v next). rewrite TableFrame. exact Five. }
  assert (Tables : locals beforeCopy 6 = hd (W 0) tables).
  { change (locals pushed 6 = hd (W 0) tables). rewrite PushFrame.
    change (locals promoted 6 = hd (W 0) tables). rewrite PromoteFrame. reflexivity. }
  assert (New : locals beforeCopy 2 = next).
  { change (locals pushed 2 = next). rewrite PushFrame.
    change (locals promoted 2 = next). rewrite PromoteFrame. exact View. }
  rewrite Delta, Tables, New in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "promote_new" [growth v next;hd (W 0) tables;next;W 0] beforeCopy)
    as [[copiedValues copied]|err] eqn:Copy; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_drop" [] (setLocs copied [7%nat] copiedValues)) as [[droppedValues dropped]|err] eqn:Drop;
    cbn [step evalArgs evalE bind] in Body; [|discriminate].
  injection Body as Signal StateEq. subst sig t vs last.
  split; [reflexivity|]. split; [reflexivity|].
  exists k,tables,grown,pointers,promoted,pushed,copiedValues,copied,droppedValues,dropped.
  exact (conj eq_refl (conj Table (conj Promote (conj Push
    (conj Memory (conj Copy (conj Drop eq_refl))))))).
Qed.

End AguaLPendingSome.
