(** A successful concrete env_push returns the exact unsigned successor.
    The overflow guard applies to the incoming view independently of the
    global allocation counter used by the two stores. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaCheckerSourceProgram AguaCheckerSourcePart014
  AguaLInstallValueEntry AguaCheckerInstallValueOwned AguaLArenaPromotionList.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingEnvPush.

Lemma lookup_push :
  lookup AguaCheckerSourceProgram "env_push" = Some AguaCheckerSourceFn0455.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add X64Words.eqb ld64 bound.

Lemma no_wrap v :
  X64Words.eqb (add v (W 1)) (W 0) = false ->
  U (add v (W 1)) = U v + 1.
Proof.
  intro Test. apply X64Words.eqb_false in Test.
  assert (One : U (W 1) = 1) by (rewrite U_W, Z.mod_small; unfold wordModulus; lia).
  pose proof (U_range v) as Bound.
  destruct (Z.eq_dec (U v + 1) wordModulus) as [Limit|Small].
  - exfalso. apply Test. apply U_injective.
    rewrite add_unsigned, One, Limit, U_W, Z.mod_same, Z.mod_0_l; unfold wordModulus; lia.
  - rewrite add_unsigned, One, Z.mod_small; lia.
Qed.

Local Ltac reduce_push Run :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl] in Run.

Theorem push fuel v ptr s values last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "env_push" [v;ptr] s = Ok (values,last) ->
  values = [add v (W 1)] /\ U (hd (W 0) values) = U v + 1.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ lookup_push Call)
    as (sig & t & Run & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Run; discriminate|].
  rewrite exec_unroll in Run. cbn [AguaCheckerSourceFn0455 body] in Run.
  reduce_push Run.
  destruct (X64Words.eqb (add v (W 1)) (W 0)) eqn:Guard;
    reduce_push Run; [discriminate|].
  destruct (U (W 4294967295) <? U ptr) eqn:Inside;
    reduce_push Run; [discriminate|].
  destruct (ld64 (heap s) (tier0 136) (add ptr (W 1))) as [key|err] eqn:Key;
    reduce_push Run; [|discriminate].
  rewrite invoke_from_run in Run. cbn [heap setLoc] in Run.
  destruct (run AguaCheckerSourceProgram k "env_row_set" [key;add v (W 1);ptr] (heap s))
    as [[ret after]|err] eqn:Row; reduce_push Run; [|discriminate].
  destruct (ld64 after (tier0 1) (W 128)) as [top|err] eqn:Top;
    reduce_push Run; [|discriminate].
  destruct (X64Words.eqb (add top (W 1)) (W 0)) eqn:Room;
    reduce_push Run; [discriminate|].
  repeat match type of Run with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_push Run; [|discriminate]
  end.
  injection Run as Signal Final. subst sig.
  rewrite Result. split; [reflexivity|exact (no_wrap v Guard)].
Qed.

Theorem install_value fuel i v ci vk s values last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_value" [i;v;ci;vk] s = Ok (values,last) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Call.
  destruct (AguaLInstallValueEntry.execution AguaCheckerSourceProgram fuel "install_value" "erec_ci"
    "install_header" "install_value_guards" "env_push" "erec_vg" i v ci vk s values last
    checker_install_value_lookup Call)
    as (k & ciValues & first & headerValues & second & guarded & pushValues & fourth &
        groupValues & fifth & _ & _ & _ & _ & Push & _ & Values & _).
  rewrite Values. exact (proj2 (push k v _ guarded pushValues fourth Push)).
Qed.
End AguaLPendingEnvPush.
Print Assumptions AguaLPendingEnvPush.push AguaLPendingEnvPush.install_value.
