(** The exact source literal guards justify expansion, typing and reduction.
    The List constructors may use different declaration-local parameter names. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel CoreLiterals.
Import ListNotations.
Set Implicit Arguments.
Module LiteralSound.
Import CoreLiterals.

Definition MonoDecl env c T := exists ci,
  Env_find env c = Some ci /\ cv_lparams (toConstantVal ci) = [] /\
  cv_type (toConstantVal ci) = T.
Definition PolyDecl env c T := exists ci p,
  Env_find env c = Some ci /\ cv_lparams (toConstantVal ci) = [p] /\
  cv_type (toConstantVal ci) = T p.

Lemma mono_guard : forall env c T,
  monoConstType (Env_find env c) T = true -> MonoDecl env c T.
Proof.
  intros env c T h; unfold monoConstType in h.
  destruct (Env_find env c) as [ci|] eqn:hf; [|discriminate].
  apply monoType_spec in h; exists ci; auto.
Qed.
Lemma poly_guard : forall env c T,
  oneLevelType (Env_find env c) T = true -> PolyDecl env c T.
Proof.
  intros env c T h; destruct (Env_find env c) as [ci|] eqn:hf; [|discriminate].
  apply oneLevelType_spec in h; destruct h as [p [hp ht]].
  exists ci,p; auto.
Qed.
Lemma nat_guard : forall env, natLitSupported env = true ->
  MonoDecl env natName (ESort (LSucc LZero)) /\
  MonoDecl env natZeroName (EConst natName []) /\
  MonoDecl env natSuccName (EForall (EConst natName []) (EConst natName [])).
Proof.
  intros env h; unfold natLitSupported in h.
  apply andb_true_iff in h as [h01 hs]; apply andb_true_iff in h01 as [hn hz].
  split; [|split].
  - unfold natIndOk in hn; destruct (Env_find env natName) as [ci|] eqn:hf; [|discriminate].
    destruct ci; try discriminate; apply monoType_spec in hn; eexists; split; [exact hf|exact hn].
  - unfold natZeroOk in hz; destruct (Env_find env natZeroName) as [ci|] eqn:hf; [|discriminate].
    destruct ci; try discriminate; apply monoType_spec in hz; eexists; split; [exact hf|exact hz].
  - unfold natSuccOk in hs; destruct (Env_find env natSuccName) as [ci|] eqn:hf; [|discriminate].
    destruct ci; try discriminate; apply monoType_spec in hs; eexists; split; [exact hf|exact hs].
Qed.
Theorem nat_supported_wf : forall env, natLitSupported env = true -> natLit_wf env.
Proof.
  intros env h; destruct (nat_guard env h) as [_ [[cz [hz [hpz _]]] [cs [hs [hps _]]]]].
  exists cz,cs; auto.
Qed.
Lemma str_guard : forall env, strLitSupported env = true ->
  natLitSupported env = true /\
  MonoDecl env stringName (ESort (LSucc LZero)) /\
  MonoDecl env stringOfListName
    (EForall (EApp (EConst listName [LZero]) (EConst charName [])) (EConst stringName [])) /\
  PolyDecl env listName listTy /\ PolyDecl env listNilName listNilTy /\
  PolyDecl env listConsName listConsTy /\
  MonoDecl env charName (ESort (LSucc LZero)) /\
  MonoDecl env charOfNatName (EForall (EConst natName []) (EConst charName [])).
Proof.
  intros env h; unfold strLitSupported in h.
  repeat rewrite andb_true_iff in h.
  destruct h as [[[[[[[hn hst] hsl] hl] hnil] hcons] hc] hcn].
  repeat split; try assumption; apply mono_guard || apply poly_guard; assumption.
Qed.
Theorem str_supported_wf : forall env, strLitSupported env = true -> strLit_wf env.
Proof.
  intros env h; destruct (str_guard env h) as [hn [_ [hs [_ [hnil [hcons [hc hcn]]]]]]].
  destruct hnil as [cn [pn [hfn [hpn _]]]], hcons as [cc [pc [hfc [hpc _]]]],
    hc as [ct [hft [hpt _]]], hcn as [co [hfo [hpo _]]], hs as [cs [hfs [hps _]]].
  split; [apply nat_supported_wf; exact hn|].
  exists cn,cc,ct,co,cs; repeat split; try assumption; rewrite hpn || rewrite hpc; reflexivity.
Qed.

Lemma infer_mono : forall env gamma c T,
  MonoDecl env c T -> instL [] [] T = T -> Infer env gamma (EConst c []) T.
Proof.
  intros env gamma c T [ci [hf [hp ht]]] hinst.
  pose proof (@Infer_const env gamma c [] ci hf) as h.
  rewrite hp,ht,hinst in h; apply h; reflexivity.
Qed.
Lemma infer_apply : forall env gamma f a A B,
  Infer env gamma f (EForall A B) -> Infer env gamma a A ->
  Infer env gamma (EApp f a) (inst0 B a).
Proof. intros; eapply Infer_app; eauto using Red_refl,DefEq_refl. Qed.

Theorem nat_ctor_infer : forall env gamma n, natLitSupported env = true ->
  Infer env gamma (natLitToConstructor n) (EConst natName []).
Proof.
  intros env gamma n hn; destruct (nat_guard env hn) as [_ [hz hs]].
  induction n as [|n ih]; simpl.
  - apply infer_mono; [exact hz|reflexivity].
  - change (Infer env gamma (EApp (EConst natSuccName []) (ELit (LitNat n)))
      (inst0 (EConst natName []) (ELit (LitNat n)))).
    apply infer_apply with (A:=EConst natName []).
    + apply infer_mono; [exact hs|reflexivity].
    + apply Infer_litNat; [apply nat_supported_wf; exact hn|exact ih].
Qed.
Theorem nat_infer : forall env gamma n, natLitSupported env = true ->
  Infer env gamma (ELit (LitNat n)) (EConst natName []).
Proof. intros; apply Infer_litNat; eauto using nat_supported_wf,nat_ctor_infer. Qed.

Definition charListTy := EApp (EConst listName [LZero]) (EConst charName []).
Definition charNilTy := EForall (ESort (LSucc LZero))
  (EApp (EConst listName [LZero]) (EBVar 0)).
Definition charConsTy := EForall (ESort (LSucc LZero))
  (EForall (EBVar 0) (EForall (EApp (EConst listName [LZero]) (EBVar 1))
    (EApp (EConst listName [LZero]) (EBVar 2)))).
Lemma nil_type_inst : forall p, instL [p] [LZero] (listNilTy p) = charNilTy.
Proof.
  intros p; unfold listNilTy,charNilTy; cbn [instL map Level_subst Level_subst_go].
  rewrite Name_eqb_refl; reflexivity.
Qed.
Lemma cons_type_inst : forall p, instL [p] [LZero] (listConsTy p) = charConsTy.
Proof.
  intros p; unfold listConsTy,charConsTy; cbn [instL map Level_subst Level_subst_go].
  rewrite Name_eqb_refl; reflexivity.
Qed.
Theorem char_list_infer : forall env gamma cs, strLitSupported env = true ->
  Infer env gamma (charListToConstructor cs) charListTy.
Proof.
  intros env gamma cs h; destruct (str_guard env h) as [hn [_ [_ [_ [hnil [hcons [hc hcn]]]]]]].
  assert (hni : Infer env gamma (EConst listNilName [LZero]) charNilTy).
  { destruct hnil as [ci [p [hf [hp ht]]]].
    pose proof (@Infer_const env gamma listNilName [LZero] ci hf) as h0.
    rewrite hp,ht,nil_type_inst in h0; apply h0; reflexivity. }
  assert (hco : Infer env gamma (EConst listConsName [LZero]) charConsTy).
  { destruct hcons as [ci [p [hf [hp ht]]]].
    pose proof (@Infer_const env gamma listConsName [LZero] ci hf) as h0.
    rewrite hp,ht,cons_type_inst in h0; apply h0; reflexivity. }
  assert (hch : Infer env gamma (EConst charName []) (ESort (LSucc LZero))).
  { apply infer_mono; [exact hc|reflexivity]. }
  assert (hcv : forall n, Infer env gamma
    (EApp (EConst charOfNatName []) (ELit (LitNat n))) (EConst charName [])).
  { intro n; change (Infer env gamma
      (EApp (EConst charOfNatName []) (ELit (LitNat n)))
      (inst0 (EConst charName []) (ELit (LitNat n)))).
    apply infer_apply with (A:=EConst natName []).
    - apply infer_mono; [exact hcn|reflexivity].
    - apply nat_infer; exact hn. }
  induction cs as [|c cs ih]; cbn [charListToConstructor].
  - exact (infer_apply hni hch).
  - pose proof (infer_apply hco hch) as h0; cbn [inst0 inst liftN] in h0.
    pose proof (infer_apply h0 (hcv c)) as h1; cbn [inst0 inst liftN] in h1.
    exact (infer_apply h1 ih).
Qed.
Theorem str_ctor_infer : forall env gamma s, strLitSupported env = true ->
  Infer env gamma (strLitToConstructor s) (EConst stringName []).
Proof.
  intros env gamma s h; destruct (str_guard env h) as [_ [_ [hs _]]].
  unfold strLitToConstructor; change (Infer env gamma
    (EApp (EConst stringOfListName []) (charListToConstructor s))
    (inst0 (EConst stringName []) (charListToConstructor s))).
  apply infer_apply with (A:=charListTy).
  - apply infer_mono; [exact hs|reflexivity].
  - apply char_list_infer; exact h.
Qed.
Theorem str_infer : forall env gamma s, strLitSupported env = true ->
  Infer env gamma (ELit (LitStr s)) (EConst stringName []).
Proof. intros; apply Infer_litStr; eauto using str_supported_wf,str_ctor_infer. Qed.

Section Semantics.
Context {V : Type} `{ST : SetTheory V} (env : Env) (m : EnvModel env) (phi : Name -> nat).
Theorem nat_infer_sound : forall gamma n, natLitSupported env = true ->
  InferSem m phi gamma (ELit (LitNat n)) (EConst natName []).
Proof. intros; apply infer_sound; apply nat_infer; assumption. Qed.
Theorem str_infer_sound : forall gamma s, strLitSupported env = true ->
  InferSem m phi gamma (ELit (LitStr s)) (EConst stringName []).
Proof. intros; apply infer_sound; apply str_infer; assumption. Qed.
Theorem nat_expansion_sound : forall gamma n, natLitSupported env = true ->
  RedSem m phi gamma (ELit (LitNat n)) (natLitToConstructor n).
Proof. intros; apply red_sound; eapply Red_natLit; apply nat_ctor_infer; assumption. Qed.
Theorem str_expansion_sound : forall gamma s, strLitSupported env = true ->
  RedSem m phi gamma (ELit (LitStr s)) (strLitToConstructor s).
Proof. intros; apply red_sound; eapply Red_strLit; apply str_ctor_infer; assumption. Qed.
End Semantics.
End LiteralSound.
Print Assumptions LiteralSound.str_infer_sound.
Print Assumptions LiteralSound.str_expansion_sound.
