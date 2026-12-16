(** Locate the constructor flattening pre-state. The auxiliary names
    and pointer names use fresh allocations independently of their input. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan
  AguaLPendingIwNames AguaLPendingIwCalls AguaLPendingBlockPins
  AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan.
Module AguaLPendingIwGuard.

Lemma ptr_list_names_code :
  lookup AguaCheckerSourceProgram "ptr_list_names" = Some AguaCheckerSourceFn1363.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem names fuel src n m vs t :
  run AguaCheckerSourceProgram fuel "ptr_list_names" [src;n] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ptr_list_names_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1363 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "ptr_names_copy" ?ps ?heap0] =>
      destruct (run prog fk "ptr_names_copy" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (AguaLPendingIwNames.names_copy _ k (top m) _ _ _ _ _ _ AguaLPendingIwNames.ptr_names_copy_code Copy
    (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.


Definition driver name := existsb (String.eqb name)
  ["block_rec_want_aux_names";"target_rec_pins_names"].
Definition allowed name n :=
  driver name || ((String.eqb name "ptr_list_names" && Nat.eqb n 2) ||
    AguaLPendingIwCalls.allowed name n).
Lemma checked : check allowed driver AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Theorem run_grows name k args m vs t :
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
  allowed name (List.length args) = true -> Grows m t.
Proof.
  revert name args m vs t.
  induction k as [k IH] using lt_wf_ind.
  assert (Ready : Below allowed k).
  { intros l Lt f xs old vals last Safe Run. exact (IH l Lt _ _ _ _ _ Run Safe). }
  intros name args m vs t Run Safe. unfold allowed in Safe.
  apply orb_true_iff in Safe as [Driver|Rest].
  - exact (ordinary allowed driver _ _ _ _ _ _ checked Ready Driver Run).
  - apply orb_true_iff in Rest as [ListNames|Other].
    + apply andb_true_iff in ListNames as [Name Arity]. apply String.eqb_eq in Name. subst name.
      destruct args as [|x [|n [|extra tail]]]; try discriminate Arity.
      exact (names _ _ _ _ _ _ Run).
    + exact (AguaLPendingIwCalls.run_grows _ _ _ _ _ _ Other Run).
Qed.

Theorem samples k shape src n m nf nc nr :
  AguaLPendingBlockPins.Samples k shape src n m nf nc nr ->
  exists j fifth, Grows m fifth /\
    AguaLPendingBlockPins.Flatten j shape nf nr src n fifth nc.
Proof.
  intros (j & lps & first & names0 & second & aux & third & named & fourth &
    pins & fifth & verdict & sixth &
    _ & _ & Lps & Names & _ & Aux & Named & Pins & _ & Rows).
  exists j,fifth. split; [|exact Rows].
  exact (chain _ _ _ (run_grows _ _ _ _ _ _ Lps eq_refl)
    (chain _ _ _ (run_grows _ _ _ _ _ _ Names eq_refl)
      (chain _ _ _ (run_grows _ _ _ _ _ _ Aux eq_refl)
        (chain _ _ _ (run_grows _ _ _ _ _ _ Named eq_refl)
                     (run_grows _ _ _ _ _ _ Pins eq_refl))))).
Qed.

End AguaLPendingIwGuard.
Print Assumptions AguaLPendingIwGuard.checked
  AguaLPendingIwGuard.names
  AguaLPendingIwGuard.run_grows
  AguaLPendingIwGuard.samples.
