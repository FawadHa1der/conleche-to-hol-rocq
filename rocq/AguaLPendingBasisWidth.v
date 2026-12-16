(** A successful install_basis_decls calls env_push once for every
    element of its actual length. The ROM result determines this length,
    including after the Eq prerequisite check for the quotient basis. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaCheckerSourcePart005 AguaCheckerSourcePart024 AguaLPendingEnvPush
  AguaLPendingSourceWidth AguaLPendingBasisCount.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLPendingSourceWidth AguaLPendingBasisCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBasisWidth.

Lemma single_code :
  lookup AguaCheckerSourceProgram "install_basis_decl" = Some AguaCheckerSourceFn0797.
Proof. reflexivity. Qed.
Lemma list_code :
  lookup AguaCheckerSourceProgram "install_basis_decls" = Some AguaCheckerSourceFn0798.
Proof. reflexivity. Qed.
Lemma check_code :
  lookup AguaCheckerSourceProgram "check_basis_decl" = Some AguaCheckerSourceFn0179.
Proof. reflexivity. Qed.

Lemma width_word kind : U (W (Z.of_nat (basis_width kind))) = Z.of_nat (basis_width kind).
Proof. destruct kind; reflexivity. Qed.

Lemma pred n :
  X64Words.eqb n (W 0) = false -> U (sub n (W 1)) = U n - 1.
Proof.
  intro Test. unfold X64Words.eqb in Test. apply Z.eqb_neq in Test.
  rewrite U_W in Test. change (U n <> 0) in Test.
  assert (One : U (W 1) = 1) by (rewrite U_W; reflexivity).
  pose proof (U_range n) as Range.
  rewrite sub_unsigned, One, Z.mod_small; lia.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub X64Words.eqb ld64 code.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma single fuel v ptr m values t :
  run AguaCheckerSourceProgram fuel "install_basis_decl" [v;ptr] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ single_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0797 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 136) (add ptr (W 1))) as [name|err];
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "env_find" [name;v] m)
    as [[found after]|err]; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) found) (W 0)); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "env_push" [v;ptr] after)
    as [[replies final]|err] eqn:Push; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result.
  exact (proj2 (AguaLPendingEnvPush.push k v ptr _ _ _ (from_run _ _ _ _ _ _ Push))).
Qed.

Theorem many fuel v ptr n m values t :
  run AguaCheckerSourceProgram fuel "install_basis_decls" [v;ptr;n] m = Ok (values,t) ->
  U (hd (W 0) values) = U v + U n.
Proof.
  revert v ptr n m values t.
  induction fuel as [|k IH]; intros v ptr n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ list_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0798 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Final. subst sig. rewrite Result.
    apply X64Words.eqb_spec in Empty. subst n.
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
    rewrite Zero, Z.add_0_r. reflexivity.
  - destruct (ld64 m (tier0 200) ptr) as [ci|err]; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "install_basis_decl" [v;ci] m)
      as [[first after]|err] eqn:Head; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "install_basis_decls"
      [hd (W 0) first;add ptr (W 1);sub n (W 1)] after)
      as [[rest final]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal Final. subst sig. rewrite Result.
    change (U (hd (W 0) rest) = U v + U n).
    rewrite (IH _ _ _ _ _ _ Tail), (single _ _ _ _ _ _ Head), (pred n Empty). lia.
Qed.

Lemma install_count k v kind m data after replies final :
  ROM m ->
  run AguaCheckerSourceProgram k "rom_basis_decls_a" [code kind] m = Ok (data,after) ->
  run AguaCheckerSourceProgram k "install_basis_decls"
    [v;hd (W 0) data;hd (W 0) (tl data)] after = Ok (replies,final) ->
  U (hd (W 0) replies) = U v + Z.of_nat (basis_width kind).
Proof.
  intros Pins Read Install.
  rewrite (many _ _ _ _ _ _ _ Install), (count _ _ _ _ _ Pins Read), width_word. reflexivity.
Qed.

Theorem check fuel v kind s values t :
  ROM (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_basis_decl" [v;code kind] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + Z.of_nat (basis_width kind).
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_code Run)
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0179 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (code kind) (W 4)); reduce_body Body.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "pin_at" [W 0] (heap s))
      as [[names m1]|err] eqn:Name; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_ci" [W 0] m1)
      as [[cis m2]|err] eqn:Ci; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "find_is" [v;hd (W 0) names;hd (W 0) cis] m2)
      as [[found m3]|err] eqn:Find; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) found) (W 0)); reduce_body Body; [discriminate|].
    pose proof (retained _ _ _ _ _ _ Pins Name) as R1.
    pose proof (retained _ _ _ _ _ _ R1 Ci) as R2.
    pose proof (retained _ _ _ _ _ _ R2 Find) as R3.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_basis_decls_a" [code kind] m3)
      as [[data m4]|err] eqn:Read; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "install_basis_decls"
      [v;hd (W 0) data;hd (W 0) (tl data)] m4)
      as [[replies final]|err] eqn:Install; reduce_body Body; [|discriminate].
    injection Body as Signal Final. subst sig. rewrite Result.
    exact (install_count k v kind m3 data m4 replies final R3 Read Install).
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_basis_decls_a" [code kind] (heap s))
      as [[data m1]|err] eqn:Read; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "install_basis_decls"
      [v;hd (W 0) data;hd (W 0) (tl data)] m1)
      as [[replies final]|err] eqn:Install; reduce_body Body; [|discriminate].
    injection Body as Signal Final. subst sig. rewrite Result.
    exact (install_count k v kind (heap s) data m1 replies final Pins Read Install).
Qed.

End AguaLPendingBasisWidth.
Print Assumptions AguaLPendingBasisWidth.single AguaLPendingBasisWidth.many
  AguaLPendingBasisWidth.check.
