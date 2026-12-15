(** A successful pending loop runs the literal check_pending function at
    every index in [0,count), threading the actual heaps. The bound on each
    index comes from the stop guard in check_pending_next. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat
  Arith.Wf_nat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandleBitOps AguaLFrontSourceLinePhysical
  AguaCheckerSourceProgram AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandleBitOps AguaLFrontSourceLinePhysical.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRange.

Lemma go_lookup :
  lookup AguaCheckerSourceProgram "check_pending_go" = Some AguaCheckerSourceFn0226.
Proof. reflexivity. Qed.
Lemma next_lookup :
  lookup AguaCheckerSourceProgram "check_pending_next" = Some AguaCheckerSourceFn0227.
Proof. reflexivity. Qed.

Inductive Ordered (tag : word) : nat -> nat -> mem -> mem -> Prop :=
| done index m : Ordered tag index index m m
| next index limit initial fuel start returned middle final :
    (index < limit)%nat ->
    Z.of_nat index < 4611686018427387904 ->
    heap start = initial ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "check_pending" [W (Z.of_nat index);tag] start = Ok (returned,middle) ->
    Ordered tag (Datatypes.S index) limit (heap middle) final ->
    Ordered tag index limit initial final.

Local Opaque AguaCheckerSourceProgram U W add X64Words.eqb invoke.

(** A nonterminal iteration makes exactly the two calls in fn0227. *)
Lemma next_calls fuel index limit tag s values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_next" [index;limit;tag] s = Ok (values,final) ->
  U index < 4611686018427387904 /\
  exists k start returned middle resume more last,
    fuel = Datatypes.S k /\ heap start = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending" [index;tag] start = Ok (returned,middle) /\
    heap resume = heap middle /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending_go" [add index (W 1);limit;tag] resume = Ok (more,last) /\
    values = [W 0] /\ heap final = heap last.
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ next_lookup Call)
    as (sig & t & Run & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [AguaCheckerSourceFn0227 body step evalC evalCmp evalE evalArgs bind
       heap locals localsInit nth] in Run.
  destruct (U (W 4611686018427387904) <=? U index) eqn:Guard;
    cbn [step evalE evalArgs bind heap locals localsInit nth] in Run; [discriminate|].
  apply Z.leb_gt in Guard.
  rewrite word_constant_value in Guard by (unfold wordModulus; lia).
  split; [exact Guard|].
  match type of Run with
  | context [invoke _ ?interpreter "check_pending" [index;tag] ?start] =>
    change interpreter with (exec AguaCheckerSourceProgram k) in Run;
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending" [index;tag] start) as [[returned middle]|err] eqn:Item;
    cbn [bind] in Run; [|discriminate];
    pose proof (@invoke_locals _ _ _ _ _ _ _ Item) as Frame
  end.
  cbn [setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs evalBin bind] in Run.
  rewrite Frame in Run. cbn [locals localsInit nth] in Run.
  match type of Run with
  | context [invoke _ ?interpreter "check_pending_go" [add index (W 1);limit;tag] ?resume] =>
    change interpreter with (exec AguaCheckerSourceProgram k) in Run;
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending_go" [add index (W 1);limit;tag] resume) as [[more last]|err] eqn:Recursive;
    cbn [bind step evalArgs evalE] in Run; [|discriminate]
  end.
  injection Run as Signal StateEq. subst sig t values final.
  exists k, (State (heap s) (localsInit [index;limit;tag])), returned, middle,
    (setLocs middle [3%nat] returned), more, last.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Item|].
  split; [reflexivity|]. split; [exact Recursive|]. split; reflexivity.
Qed.

Theorem bounded fuel tag :
  forall index limit s values final,
  (index <= limit)%nat -> Z.of_nat limit < wordModulus ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "check_pending_go"
    [W (Z.of_nat index); W (Z.of_nat limit); tag] s = Ok (values,final) ->
  values = [W 0] /\ Ordered tag index limit (heap s) (heap final).
Proof.
  induction fuel using lt_wf_ind.
  intros index limit s values final Bound Fits Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ go_lookup Call)
    as (sig & t & Run & Values & Final).
  destruct fuel as [|fuel]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [AguaCheckerSourceFn0226 body step evalC evalCmp evalE evalArgs bind
       heap locals localsInit nth] in Run.
  destruct (X64Words.eqb (W (Z.of_nat index)) (W (Z.of_nat limit))) eqn:Same;
    cbn [step evalE evalArgs bind heap locals localsInit nth] in Run.
  - apply eqb_spec in Same. apply (f_equal U) in Same.
    rewrite !word_constant_value in Same by lia.
    assert (index = limit) by lia. subst limit.
    injection Run as Signal StateEq. subst sig t values final.
    split; [reflexivity|constructor].
  - apply eqb_false in Same.
    assert (Before : (index < limit)%nat).
    { destruct (Nat.eq_dec index limit) as [E|E]; [subst limit; contradiction|lia]. }
    match type of Run with
    | context [invoke _ ?interpreter "check_pending_next" ?args ?start] =>
      change interpreter with (exec AguaCheckerSourceProgram fuel) in Run;
      destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
        "check_pending_next" args start) as [[nextValues nextFinal]|err] eqn:Called;
      cbn [bind step evalE evalArgs] in Run; [|discriminate]
    end.
    destruct (next_calls _ _ _ _ _ _ _ Called)
      as [Small (k & start & returned & middle & resume & more & last &
                   Fuel & Heap & Item & Resume & Recursive & _ & Last)].
    rewrite word_constant_value in Small by lia.
    rewrite line_natural_next in Recursive.
    replace (index + 1)%nat with (Datatypes.S index) in Recursive by lia.
    destruct (H k ltac:(lia) (Datatypes.S index) limit resume more last
      ltac:(lia) Fits Recursive) as [_ Tail].
    injection Run as Signal StateEq. subst sig t values final.
    split; [reflexivity|].
    change (Ordered tag index limit (heap s) (heap nextFinal)).
    rewrite Last. eapply next with (fuel:=k) (start:=start) (returned:=returned) (middle:=middle).
    + exact Before.
    + exact Small.
    + exact Heap.
    + exact Item.
    + rewrite <- Resume. exact Tail.
Qed.

Theorem complete fuel count tag s values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending_go" [W 0;count;tag] s = Ok (values,final) ->
  values = [W 0] /\ Ordered tag 0 (Z.to_nat (U count)) (heap s) (heap final).
Proof.
  intro Call. pose proof (U_range count) as Fits.
  apply (bounded fuel tag 0 (Z.to_nat (U count)) s values final); [lia| |].
  - rewrite Z2Nat.id by lia. exact (proj2 Fits).
  - rewrite Z2Nat.id by lia. rewrite W_U. exact Call.
Qed.

Theorem at_index tag lo hi initial final i :
  Ordered tag lo hi initial final -> (lo <= i < hi)%nat ->
  Z.of_nat i < 4611686018427387904 /\
  exists fuel start returned middle,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "check_pending" [W (Z.of_nat i);tag] start = Ok (returned,middle) /\
    Ordered tag (Datatypes.S i) hi (heap middle) final.
Proof.
  intro Trace. induction Trace as [index m|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - lia.
  - intro Inside. destruct (Nat.eq_dec i index) as [Same|Other].
    + subst i. split; [exact Small|].
      exists fuel,start,returned,middle. exact (conj Item Tail).
    + apply IH. lia.
Qed.

End AguaLPendingRange.
Print Assumptions AguaLPendingRange.complete.
Print Assumptions AguaLPendingRange.at_index.
