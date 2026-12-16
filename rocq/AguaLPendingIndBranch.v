(** Separate the two successful inductive branches. A basis match installs
    exactly as many constants as there were input records. A non-basis
    acceptance must reach the concrete check_block call after both guards. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBasisPin
  AguaLPendingBasisCount AguaLPendingBasisWidth AguaLPendingSourceWidth
  AguaCheckerSourceProgram AguaCheckerSourcePart006 AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLPendingSourceWidth AguaLPendingBasisCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingIndBranch.

Lemma guard_code : lookup AguaCheckerSourceProgram "check_shapeless" = Some AguaCheckerSourceFn0229.
Proof. reflexivity. Qed.
Lemma ind_code : lookup AguaCheckerSourceProgram "check_ind_decl" = Some AguaCheckerSourceFn0223.
Proof. reflexivity. Qed.

Definition Pinned k v src n m :=
  exists data ready kind replies final,
    run AguaCheckerSourceProgram k "basis_pin_hit" [src;n] m = Ok (data,ready) /\
    X64Words.eqb (hd (W 0) data) (W 0) = false /\
    hd (W 0) (tl data) = code kind /\ kind <> BasisQuot /\
    U n = Z.of_nat (basis_width kind) /\
    run AguaCheckerSourceProgram k "check_basis_decl" [v;code kind] ready =
      Ok (replies,final).

Definition Reached k src n p m shape site :=
  exists data ready params checked parts,
    run AguaCheckerSourceProgram k "basis_pin_hit" [src;n] m = Ok (data,ready) /\
    X64Words.eqb (hd (W 0) data) (W 0) = true /\
    run AguaCheckerSourceProgram k "ind_params_ok" [p;src;n] ready =
      Ok (params,checked) /\
    X64Words.eqb (hd (W 0) params) (W 0) = false /\
    run AguaCheckerSourceProgram k "block_parts" [p;src;n] checked =
      Ok (parts,site) /\
    X64Words.eqb (hd (W 0) parts) (W 0) = false /\
    hd (W 0) (tl parts) = shape.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add mul X64Words.eqb ld64 code.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma shapeless fuel v src n m values t :
  run AguaCheckerSourceProgram fuel "check_shapeless" [v;src;n] m = Ok (values,t) ->
  False.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ guard_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0229 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "check_shapeless_formers" [v;src;n] m)
    as [[result final]|err]; reduce_body Body; discriminate.
Qed.

Theorem branches fuel v src n p m values after :
  ROM m ->
  run AguaCheckerSourceProgram fuel "check_ind_decl" [v;src;n;p] m = Ok (values,after) ->
  exists k, fuel = Datatypes.S k /\
    ((Pinned k v src n m /\ U (hd (W 0) values) = U v + U n) \/
     exists shape site replies final,
       Reached k src n p m shape site /\
       run AguaCheckerSourceProgram k "check_block" [v;src;n;shape] site =
          Ok (replies,final) /\
       hd (W 0) values = hd (W 0) replies).
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ind_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  exists k. split; [reflexivity|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0223 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "basis_pin_hit" [src;n] m)
    as [[data ready]|err] eqn:Pin; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) data) (W 0)) eqn:Miss; reduce_body Body.
  - right. rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "ind_params_ok" [p;src;n] ready)
      as [[params checked]|err] eqn:Param; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) params) (W 0)) eqn:Guard;
      reduce_body Body; [discriminate|].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "block_parts" [p;src;n] checked)
      as [[parts site]|err] eqn:Parts; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) parts) (W 0)) eqn:NoShape; reduce_body Body.
    + rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
      destruct (run AguaCheckerSourceProgram k "check_shapeless" [v;src;n] site)
        as [[out final]|err] eqn:Call; reduce_body Body; [|discriminate].
      exfalso. exact (shapeless _ _ _ _ _ _ _ Call).
    + rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
      destruct (run AguaCheckerSourceProgram k "check_block"
        [v;src;n;hd (W 0) (tl parts)] site)
        as [[replies final]|err] eqn:Call; reduce_body Body; [|discriminate].
      injection Body as Signal Final. subst sig. rewrite Result.
      exists (hd (W 0) (tl parts)),site,replies,final.
      split; [|exact (conj Call eq_refl)].
      exists data,ready,params,checked,parts.
      exact (conj Pin (conj Miss (conj Param (conj Guard (conj Parts (conj NoShape eq_refl)))))).
  - left. rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "check_basis_decl" [v;hd (W 0) (tl data)] ready)
      as [[replies final]|err] eqn:Call; reduce_body Body; [|discriminate].
    injection Body as Signal Final. subst sig. rewrite Result.
    destruct (AguaLPendingBasisPin.hit k src n m data ready Pins Pin Miss)
      as (kind & Kind & Width & Other).
    rewrite Kind in Call. split.
    + exists data,ready,kind,replies,final.
      exact (conj Pin (conj Miss (conj Kind (conj Other (conj Width Call))))).
    + rewrite Width.
      exact (AguaLPendingBasisWidth.check k v kind (State ready (localsInit [])) replies _
        (retained _ _ _ _ _ _ Pins Pin) (from_run _ _ _ _ _ _ Call)).
Qed.

End AguaLPendingIndBranch.
Print Assumptions AguaLPendingIndBranch.shapeless AguaLPendingIndBranch.branches.
