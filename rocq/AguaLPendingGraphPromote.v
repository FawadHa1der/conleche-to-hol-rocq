(** Recover the actual promotion calls in both installation arms.
    A pending append changes the queue but preserves the four graphs.
    Only the promotion calls still need a graph extension proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaLevelScratchInvariant AguaLPendingSome AguaLPendingArms
  AguaLPendingAppend AguaLPendingGraphQueue AguaLPendingGraphState
  AguaLPendingGraphVisit AguaCheckerSourceProgram AguaCheckerSourcePart026.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaLevelScratchInvariant AguaLPendingSome AguaLPendingArms
  AguaLPendingAppend AguaLPendingGraphState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphPromote.

Definition Opened x m :=
  exists y, Observed y m /\ PersistentLevelChildren (lg y) /\ Grows x y.

Lemma close x original fuel s values t :
  Observed x original -> Closed x -> Opened x (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_drop" [] s = Ok (values,t) ->
  Grown x (heap t).
Proof.
  intros Old Off (y & Now & Children & More) Run.
  exists (cleared y false).
  exact (conj (AguaLPendingGraphState.drop _ _ _ _ _ Now Children Run)
    (conj eq_refl (AguaLPendingGraphVisit.retain _ _ _ Old Off More))).
Qed.

Lemma counted x k nt s values t :
  Opened x (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_grown" [nt] s = Ok (values,t) -> Opened x (heap t).
Proof.
  intros (y & Now & Rest) Call.
  exists y. exact (conj (AguaLPendingGraphQueue.count _ _ _ _ _ _ Call Now) Rest).
Qed.

Lemma queued x m g i v : Opened x m -> Opened x (pendPushMem m g i v).
Proof.
  intros (y & Now & Rest).
  exists y. exact (conj (AguaLPendingGraphQueue.push _ _ _ _ _ Now) Rest).
Qed.

Definition Promotes x k name args s :=
  forall vs t,
    Opened x (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name args s = Ok (vs,t) ->
    Opened x (heap t).

Definition Immediate x fuel v next nt m :=
  forall k tables grown,
    fuel = Datatypes.S k ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "tbl_grown" [nt]
      (ready m v next nt) = Ok (tables,grown) ->
    Promotes x k "promote_new" [growth v next;hd (W 0) tables;next;W 1]
      (setLocs grown [4%nat] tables).

Local Opaque AguaCheckerSourceProgram W U sub invoke.

Theorem immediate x original fuel v next nt s vs last :
  Observed x original -> Closed x -> Opened x (heap s) ->
  Immediate x fuel v next nt (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_none" [v;next;nt] s = Ok (vs,last) -> Grown x (heap last).
Proof.
  intros Old Off Current Rule Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ none_lookup Call)
    as (sig & t & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll, entry in Body.
  set (initial := ready (heap s) v next nt) in *.
  assert (Args : locals initial 2 = nt /\ locals initial 3 = growth v next /\
    locals initial 1 = next /\ heap initial = heap s).
  { unfold initial, ready, growth. destruct (U v <=? U next); repeat split; reflexivity. }
  destruct Args as (Two & Three & One & Start).
  cbn [tail step evalArgs evalE bind] in Body. rewrite Two in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_grown" [nt] initial) as [[tables grown]|err] eqn:Table;
    cbn [step evalArgs evalE bind] in Body; [|discriminate].
  pose proof (@invoke_locals _ _ _ _ _ _ _ Table) as Same.
  set (copyStart := setLocs grown [4%nat] tables) in *.
  assert (Delta : locals copyStart 3 = growth v next).
  { change (locals grown 3 = growth v next). rewrite Same. exact Three. }
  assert (View : locals copyStart 1 = next).
  { change (locals grown 1 = next). rewrite Same. exact One. }
  assert (Tables : locals copyStart 4 = hd (W 0) tables) by reflexivity.
  rewrite Delta, Tables, View in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "promote_new" [growth v next;hd (W 0) tables;next;W 1] copyStart)
    as [[copies copied]|err] eqn:Copy; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_drop" [] (setLocs copied [5%nat] copies))
    as [[drops dropped]|err] eqn:Drop; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  injection Body as Signal StateEq. subst sig t vs last.
  assert (OpenStart : Opened x (heap initial)) by (rewrite Start; exact Current).
  pose proof (counted _ _ _ _ _ _ OpenStart Table) as Before.
  pose proof (Rule _ _ _ eq_refl Table _ _ Before Copy) as Kept.
  exact (close x original k (setLocs copied [5%nat] copies) _ _ Old Off Kept Drop).
Qed.

Definition Deferred x fuel i v next nt g m :=
  forall k tables grown,
    fuel = Datatypes.S k ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_grown" [nt] (afterGrowth m i v next nt g) = Ok (tables,grown) ->
    Promotes x k "promote_vg" [g;next] (setLocs grown [6%nat] tables) /\
    forall pointers promoted pushed,
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "promote_vg" [g;next] (setLocs grown [6%nat] tables) = Ok (pointers,promoted) ->
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "pend_push" [hd (W 0) pointers;i;v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) ->
      Promotes x k "promote_new" [growth v next;hd (W 0) tables;next;W 0]
        (setLocs pushed [7%nat] [W 0]).

Theorem deferred x original fuel i v next nt g s values t :
  Observed x original -> Closed x -> Opened x (heap s) ->
  Deferred x fuel i v next nt g (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (values,t) -> Grown x (heap t).
Proof.
  intros Old Off Current Rule Call.
  destruct (AguaLPendingSome.execution _ _ _ _ _ _ _ _ _ Call)
    as (_ & _ & k & tables & grown & pointers & promoted & pushed & copies & copied &
        ws & after & Fuel & Table & Promote & Push & Payload & Copy & Drop & Final).
  destruct (Rule _ _ _ Fuel Table) as [First Next].
  assert (Initial : Opened x (heap (afterGrowth (heap s) i v next nt g))).
  { unfold afterGrowth. destruct (U v <=? U next); exact Current. }
  pose proof (counted _ _ _ _ _ _ Initial Table) as Before.
  pose proof (First _ _ Before Promote) as Seen.
  assert (Sent : Opened x (heap pushed)).
  { rewrite Payload. exact (queued _ _ _ _ _ Seen). }
  pose proof (Next _ _ _ Promote Push _ _ Sent Copy) as Kept.
  rewrite Final. exact (close x original k (setLocs copied [7%nat] copies) _ _ Old Off Kept Drop).
Qed.

End AguaLPendingGraphPromote.
Print Assumptions AguaLPendingGraphPromote.immediate AguaLPendingGraphPromote.deferred.
