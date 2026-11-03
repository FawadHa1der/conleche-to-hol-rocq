(** The seven source recurrence laws imply the actual structural native
    reduct readings. Only installed operations and dependencies are used;
    the source power cutoff and Bool constant outputs are preserved. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.BinNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics CoreLiterals CoreNative
  LiteralSound NatOperationChecks NatRecurrenceValues.
Import ListNotations.
Unset Implicit Arguments.
Module NatRecurrenceGround.
Import CoreLiterals CoreNative NatOperationChecks.
Lemma dependencies_stored : forall env c, natOpGuard env c=true ->
  forall n, In n (natOpDeps c) -> natOpStored env n=true.
Proof.
  intros env c hg n hn; unfold natOpGuard in hg.
  apply andb_true_iff in hg as [hg hb]; apply andb_true_iff in hg as [hNat hdeps].
  apply forallb_forall with (x:=n) in hdeps; [|exact hn].
  unfold natOpStored; destruct (Env_find env n) as [ci|]; [destruct ci|]; try discriminate; reflexivity.
Qed.
Lemma boolean_guard : forall env c, Name_eqb c natBeqName || Name_eqb c natBleName=true ->
  natOpGuard env c=true ->
  monoConstType (Env_find env boolTrueName) (EConst boolName [])=true /\
  monoConstType (Env_find env boolFalseName) (EConst boolName [])=true.
Proof.
  intros env c hc hg; unfold natOpGuard in hg; apply andb_true_iff in hg as [_ hg].
  rewrite hc in hg; cbn in hg; apply andb_true_iff; exact hg.
Qed.
Section Ground.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (cval : Name -> (Name -> nat) -> V) (phi : Name -> nat).
Definition value c := interp cval env phi (fun _ => empty) (EConst c []).
Definition number n := interp_natLit cval phi n.
Definition enabled c := natOpStored env c=true.
Hypothesis laws : NatRecurrenceValues.Laws app value number enabled.
Lemma successor : natLitSupported env=true -> forall n,
  number (S n)=NatRecurrenceValues.op1 app value natSuccName (number n).
Proof.
  intros hn n; destruct (LiteralSound.nat_guard env hn) as [_ [_ [ci [hf [hp ht]]]]].
  unfold number,NatRecurrenceValues.op1,value; cbn [interp interp_natLit]; rewrite hf,hp; reflexivity.
Qed.
Lemma bool_wd : forall c (b : bool), Name_eqb c natBeqName || Name_eqb c natBleName=true -> natOpGuard env c=true -> forall rho,
  WellDenoted cval env phi rho (EConst (if b then boolTrueName else boolFalseName) []).
Proof.
  intros c b hc hg rho; destruct (boolean_guard env c hc hg) as [ht hf]; destruct b.
  - destruct (LiteralSound.mono_guard env boolTrueName (EConst boolName []) ht) as [ci [hci [hp rest]]].
    exists ci; rewrite hp; auto.
  - destruct (LiteralSound.mono_guard env boolFalseName (EConst boolName []) hf) as [ci [hci [hp rest]]].
    exists ci; rewrite hp; auto.
Qed.
Theorem structural : forall c a b out,
  Name_mem c natOpNames=true -> Name_mem c binaryNames=true -> natOpStored env c=true ->
  natOpGuard env c=true -> natOpResult c a b=Some out -> forall rho,
    WellDenoted cval env phi rho out /\
    interp cval env phi rho (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b)))=
    interp cval env phi rho out.
Proof.
  intros c a b out hc hbin hs hg hr rho.
  assert (hn : natLitSupported env=true).
  { unfold natOpGuard in hg; apply andb_true_iff in hg as [hg _]; apply andb_true_iff in hg as [hg _]; exact hg. }
  assert (hpred : c=natPredName -> False) by (intro he; subst c; discriminate).
  unfold natOpNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c.
  - contradiction (hpred eq_refl).
  - change (Some (ELit (LitNat (a+b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + change (NatRecurrenceValues.op2 app value natAddName (number a) (number b)=number (a+b)).
      exact (NatRecurrenceValues.add app value number (successor hn) enabled laws hs a b).
  - change (Some (ELit (LitNat (a-b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + change (NatRecurrenceValues.op2 app value natSubName (number a) (number b)=number (a-b)).
      apply (NatRecurrenceValues.sub app value number enabled laws hs).
      exact (dependencies_stored env natSubName hg natPredName (or_introl eq_refl)).
  - change (Some (ELit (LitNat (a*b)))=Some out) in hr; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + change (NatRecurrenceValues.op2 app value natMulName (number a) (number b)=number (a*b)).
      apply (NatRecurrenceValues.mul app value number (successor hn) enabled laws hs).
      exact (dependencies_stored env natMulName hg natAddName (or_introl eq_refl)).
  - change ((if N.ltb 16777216%N (N.of_nat b) then None else Some (ELit (LitNat (Nat.pow a b))))=Some out) in hr.
    destruct (N.ltb 16777216%N (N.of_nat b)); [discriminate|]; inversion hr; subst out; split.
    + exact (LiteralSound.nat_supported_wf env hn).
    + change (NatRecurrenceValues.op2 app value natPowName (number a) (number b)=number (Nat.pow a b)).
      apply (NatRecurrenceValues.pow app value number (successor hn) enabled laws hs).
      * exact (dependencies_stored env natPowName hg natMulName (or_intror (or_introl eq_refl))).
      * exact (dependencies_stored env natPowName hg natAddName (or_introl eq_refl)).
  - change (Some (EConst (if a =? b then boolTrueName else boolFalseName) [])=Some out) in hr; inversion hr; subst out; split.
    + apply bool_wd with (c:=natBeqName); [reflexivity|exact hg].
    + change (NatRecurrenceValues.op2 app value natBeqName (number a) (number b)=value (if a =? b then boolTrueName else boolFalseName)).
      exact (NatRecurrenceValues.beq app value number enabled laws hs a b).
  - change (Some (EConst (if a <=? b then boolTrueName else boolFalseName) [])=Some out) in hr; inversion hr; subst out; split.
    + apply bool_wd with (c:=natBleName); [reflexivity|exact hg].
    + change (NatRecurrenceValues.op2 app value natBleName (number a) (number b)=value (if a <=? b then boolTrueName else boolFalseName)).
      exact (NatRecurrenceValues.ble app value number enabled laws hs a b).
Qed.
End Ground.
End NatRecurrenceGround.
Print Assumptions NatRecurrenceGround.structural.
