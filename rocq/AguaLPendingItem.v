(** One original pending dispatch. The two checked reads happen after
    scratch_enter. The checker takes visibility before the value-group handle,
    and scratch_drop supplies the heap returned to the traversal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaCheckerSourceProgram AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingItem.

Lemma pending_lookup :
  lookup AguaCheckerSourceProgram "check_pending" = Some AguaCheckerSourceFn0225.
Proof. reflexivity. Qed.

Lemma addresses index : U index < 4611686018427387904 ->
  U (mul (W 3) index) = 3 * U index /\
  U (add (mul (W 3) index) (W 2)) = 3 * U index + 2.
Proof.
  intro Guard. pose proof (U_range index).
  assert (Base : U (mul (W 3) index) = 3 * U index).
  { rewrite mul_unsigned. change (U (W 3)) with 3.
    apply Z.mod_small. unfold wordModulus. lia. }
  split; [exact Base|].
  rewrite add_unsigned, Base. change (U (W 2)) with 2.
  apply Z.mod_small. unfold wordModulus. lia.
Qed.

Local Opaque AguaCheckerSourceProgram U W add mul ld64.

Definition ItemAt k index tag initial final :=
  U index < 4611686018427387904 /\
  exists evs entered group visibility cvs checkedState dvs dropped,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "scratch_enter" []
      (State initial (localsInit [index;tag])) = Ok (evs,entered) /\
    ld64 (heap entered) (tier0 137) (mul (W 3) index) = Ok group /\
    ld64 (heap entered) (tier0 137) (add (mul (W 3) index) (W 2)) = Ok visibility /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "check_value_group" [visibility;group]
      (setLoc (setLoc (setLocs entered [4%nat] evs) 2 group) 3 visibility) = Ok (cvs,checkedState) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "scratch_drop" []
      (setLocs checkedState [4%nat] cvs) = Ok (dvs,dropped) /\
    final = heap dropped.

Definition Item index tag initial final := exists k, ItemAt k index tag initial final.

Theorem item_exact fuel index tag start returned final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending" [index;tag] start = Ok (returned,final) ->
  returned = [W 0] /\ locals final = locals start /\
  exists k, fuel = Datatypes.S k /\ ItemAt k index tag (heap start) (heap final).
Proof.
  intro Call.
  destruct (@invoke_body AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending" AguaCheckerSourceFn0225 [index;tag] start returned final pending_lookup Call)
    as (sig & last & Run & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  set (entry := State (heap start) (localsInit [index;tag])) in *.
  cbn [AguaCheckerSourceFn0225 body step evalE evalC evalCmp evalArgs evalBin bind] in Run.
  assert (Arg : locals entry 0 = index) by reflexivity. rewrite Arg in Run.
  destruct (U (W 4611686018427387904) <=? U index) eqn:Guard;
    cbn [step evalE evalArgs bind] in Run; [discriminate|].
  apply Z.leb_gt in Guard.
  rewrite U_W, Z.mod_small in Guard by (unfold wordModulus; lia).
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_enter" [] entry) as [[evs entered]|err] eqn:Enter;
    cbn [step evalE evalBin bind] in Run; [|discriminate].
  set (ready := setLocs entered [4%nat] evs) in *.
  assert (Index : locals ready 0 = index).
  { change (locals entered 0 = index).
    rewrite (@invoke_locals _ _ _ _ _ _ _ Enter). exact Arg. }
  assert (Before : heap ready = heap entered) by reflexivity.
  rewrite Index, Before in Run.
  destruct (ld64 (heap entered) (tier0 137) (mul (W 3) index)) as [group|err] eqn:Group;
    cbn [step evalE evalBin bind] in Run; [|discriminate].
  set (first := setLoc ready 2 group) in *.
  assert (Again : locals first 0 = index) by exact Index.
  assert (Unchanged : heap first = heap entered) by reflexivity.
  rewrite Again, Unchanged in Run.
  destruct (ld64 (heap entered) (tier0 137) (add (mul (W 3) index) (W 2))) as [visibility|err] eqn:Visibility;
    cbn [step evalE evalArgs bind] in Run; [|discriminate].
  set (both := setLoc first 3 visibility) in *.
  assert (Third : locals both 3 = visibility) by reflexivity.
  assert (Second : locals both 2 = group) by reflexivity.
  rewrite Third, Second in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "check_value_group" [visibility;group] both) as [[cvs checkedState]|err] eqn:Check;
    cbn [step evalE evalArgs bind] in Run; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_drop" [] (setLocs checkedState [4%nat] cvs)) as [[dvs dropped]|err] eqn:Drop;
    cbn [step evalE evalArgs bind] in Run; [|discriminate].
  injection Run as Signal Last. subst sig last returned final.
  split; [reflexivity|]. split; [reflexivity|].
  exists k. split; [reflexivity|]. split; [exact Guard|].
  exists evs,entered,group,visibility,cvs,checkedState,dvs,dropped.
  exact (conj Enter (conj Group (conj Visibility (conj Check (conj Drop eq_refl))))).
Qed.

Theorem item fuel index tag start returned final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending" [index;tag] start = Ok (returned,final) ->
  returned = [W 0] /\ Item index tag (heap start) (heap final).
Proof.
  intro Call. destruct (item_exact _ _ _ _ _ _ Call) as (Values & _ & k & _ & Trace).
  split; [exact Values|]. exists k. exact Trace.
Qed.

End AguaLPendingItem.
Print Assumptions AguaLPendingItem.addresses.
Print Assumptions AguaLPendingItem.item_exact.
Print Assumptions AguaLPendingItem.item.
