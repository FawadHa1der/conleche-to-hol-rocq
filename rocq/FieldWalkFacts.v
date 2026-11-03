(** Inversion of the actual constructor field walk and U4 guard.
    Each field derivation is recovered from its own executed positivity
    call; the original fields, normalized fields and kinds stay aligned. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorFieldWalk.
Import BlockInstallation BlockPositivity FlatPositivity.
Section Walk.
Variables (ops : CheckerOps) (env : Env) (ctx : NestCtx) (prog : list NestHole).
Inductive FieldsD : nat -> nat -> Expr -> list NestFieldKind -> list Expr -> list Expr -> Expr -> Prop :=
  | fields_nil : forall dep e, FieldsD 0 dep e [] [] [] e
  | fields_cons : forall n dep a b kind nf kinds ads nds rest,
      FlatD ops env ctx prog dep 0 a kind nf ->
      FieldsD n (S dep) (instantiate1 b (EFVar dep a) 0) kinds ads nds rest ->
      FieldsD (S n) dep (EForall a b) (kind::kinds) (a::ads) (nf::nds) rest.
Theorem nestFields_flat_deriv : forall n fuel base j e st kinds nds rest st',
  nestFields (nestPos ops env ctx fuel) prog base n j e st=ret(kinds,(nds,(rest,st'))) ->
  forallb kindFlat kinds=true -> exists ads, FieldsD n (base+j) e kinds ads nds rest.
Proof.
  induction n; intros fuel base j e st kinds nds rest st' hr hk; cbn [nestFields] in hr.
  - inversion hr; subst; exists []; constructor.
  - destruct e; try discriminate; apply bind_ok in hr as [[kind [nf st1]] [hfield hr]].
    apply bind_ok in hr as [[ks [ns [tail st2]]] [hrest hr]]; inversion hr; subst kinds nds rest st'.
    apply andb_true_iff in hk as [hk hks].
    destruct (IHn fuel base (S j) _ st1 ks ns tail st2 hrest hks) as [ads hd].
    exists (e1::ads); econstructor.
    + eapply nestPos_flat_deriv; eauto.
    + replace (S(base+j)) with (base+S j) by lia; exact hd.
Qed.
Lemma fieldsD_lengths : forall n dep e kinds ads nds rest,
  FieldsD n dep e kinds ads nds rest -> length kinds=n /\ length ads=n /\ length nds=n.
Proof. intros n dep e kinds ads nds rest hd; induction hd; simpl; [auto|lia]. Qed.
Lemma fieldsD_indexed : forall n dep e kinds ads nds rest,
  FieldsD n dep e kinds ads nds rest -> forall j a, nth_error ads j=Some a ->
  exists kind nf, nth_error kinds j=Some kind /\ nth_error nds j=Some nf /\ FlatD ops env ctx prog (dep+j) 0 a kind nf.
Proof.
  intros n dep e kinds ads nds rest hd; induction hd; intros [|j] a0 ha; simpl in ha; try discriminate.
  - inversion ha; subst a0; exists kind,nf; repeat split; auto; rewrite Nat.add_0_r; assumption.
  - destruct (IHhd j a0 ha) as [k [nf' [hk [hn hd']]]]; exists k,nf'; split; [exact hk|split; [exact hn|]].
    replace (dep+S j) with (S dep+j) by lia; exact hd'.
Qed.
End Walk.
Definition U4 kinds n ty := negb(existsb(fun i=>negb(kindOrdinary(nth i kinds Ordinary)) && structUsedLater ty 0 i)(seq 0 n))=true.
Theorem u4_nonordinary_unused : forall kinds n ty, U4 kinds n ty -> forall i,
  i<n -> kindOrdinary(nth i kinds Ordinary)=false -> structUsedLater ty 0 i=false.
Proof.
  intros kinds n ty hu i hi hk; unfold U4 in hu; apply negb_true_iff in hu.
  destruct (structUsedLater ty 0 i) eqn:he; [|reflexivity].
  assert (ht : existsb(fun i=>negb(kindOrdinary(nth i kinds Ordinary)) && structUsedLater ty 0 i)(seq 0 n)=true).
  { apply existsb_exists; exists i; split; [apply in_seq; lia|rewrite hk,he; reflexivity]. }
  congruence.
Qed.
End ConstructorFieldWalk.
Print Assumptions ConstructorFieldWalk.nestFields_flat_deriv.
Print Assumptions ConstructorFieldWalk.u4_nonordinary_unused.
