(** Typed scalar expressions inside the actual WF characteristic
    statements. The two Nat variables occupy source fvar slots zero/one
    at any context depth at least two, including depth-four certification. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics Kernel BasisSyntax CoreLiterals CoreNative
  LiteralSound OpenTyping SourceNative NatOperationChecks NatEquationContext NatEquationTyping.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfTyping.
Import CoreLiterals CoreNative OpenTyping NatOperationChecks NatEquationContext.
Fixpoint natFrag bins e := match e with
  | EFVar i ty=>(i <? 2) && eqExpr ty natTy
  | EConst n []=>Name_eqb n natZeroName
  | EApp (EConst n []) a=>Name_eqb n natSuccName && natFrag bins a
  | EApp (EApp (EConst n []) a) b=>
      Name_mem n bins && negb (Name_eqb n natPredName) &&
      negb (Name_eqb n natBeqName || Name_eqb n natBleName) && natFrag bins a && natFrag bins b
  | _=>false end.
Definition NatSlots d g := 2<=d /\ nth_error g (d-1)=Some natTy /\ nth_error g (d-2)=Some natTy.
Lemma variable : forall env d g i, NatSlots d g -> i<2 ->
  Infer env g (readAt d (EFVar i natTy)) natTy.
Proof.
  intros env d g i [hd [h0 h1]] hi; assert (i=0 \/ i=1) by lia; destruct H; subst.
  - change (Infer env g (EBVar (d-1-0)) (liftN (S (d-1-0)) 0 natTy)); apply Infer_bvar.
    replace (d-1-0) with (d-1) by lia; exact h0.
  - change (Infer env g (EBVar (d-1-1)) (liftN (S (d-1-1)) 0 natTy)); apply Infer_bvar.
    replace (d-1-1) with (d-2) by lia; exact h1.
Qed.
Lemma binary_pin_nat : forall env c,
  natOpStoredOk env c=true -> Name_eqb c natPredName=false ->
  Name_eqb c natBeqName || Name_eqb c natBleName=false ->
  LiteralSound.MonoDecl env c (EForall natTy (EForall natTy natTy)).
Proof.
  intros env c hp hpred hb; pose proof (NatEquationTyping.pinned_decl env c hp) as h.
  unfold NatEquationTyping.pinnedTy in h; rewrite hpred in h.
  unfold SourceNative.binaryCod in h; rewrite hb in h; exact h.
Qed.
Fixpoint weight e := match e with EApp f a=>S (weight f+weight a)|_=>1 end.
Theorem nat_typed : forall bins env d g, natLitSupported env=true -> NatSlots d g ->
  (forall c, Name_mem c bins=true -> natOpStoredOk env c=true) ->
  forall e, natFrag bins e=true -> Infer env g (readAt d e) natTy.
Proof.
  intros bins env d g hn hslots hp.
  assert (go : forall n e, weight e<n -> natFrag bins e=true -> Infer env g (readAt d e) natTy).
  { intro n; induction n as [|n ih]; intros e hw h; [lia|].
    destruct e as [i|i ty|u|c us|f a|A b|A B|A v b|lit|sn i e]; try discriminate.
    - cbn [natFrag] in h; apply andb_true_iff in h as [hi ht]; apply eqExpr_true in ht; subst ty.
      apply variable; [exact hslots|apply Nat.ltb_lt; exact hi].
    - destruct us; [|discriminate]; cbn [natFrag] in h; apply Name_eqb_eq in h; subst c.
      destruct (LiteralSound.nat_guard env hn) as [_ [hz _]].
      apply LiteralSound.infer_mono; [exact hz|reflexivity].
    - destruct f as [j|j ty|u|c us|f b|A b|A B|A v b|lit|sn j e]; try discriminate.
      + destruct us; [|discriminate]; cbn [natFrag] in h; apply andb_true_iff in h as [hc ha].
        apply Name_eqb_eq in hc; subst c.
        change (Infer env g (app1 natSuccName (readAt d a)) natTy).
        apply NatEquationTyping.unary; [destruct (LiteralSound.nat_guard env hn) as [_ [_ hs]]; exact hs|].
        apply ih; [cbn [weight] in hw; lia|exact ha].
      + destruct f as [j|j ty|u|c us|f b'|A b'|A B|A v b'|lit|sn j e]; try discriminate.
        destruct us; [|discriminate]; cbn [natFrag] in h.
        apply andb_true_iff in h as [h ha]; apply andb_true_iff in h as [h hb];
          apply andb_true_iff in h as [h hbool]; apply andb_true_iff in h as [hc hpred].
        apply negb_true_iff in hpred,hbool.
        change (Infer env g (app2 c (readAt d b) (readAt d a)) natTy).
        apply NatEquationTyping.binary.
        * apply binary_pin_nat; [apply hp; exact hc|exact hpred|exact hbool].
        * apply ih; [cbn [weight] in hw; lia|exact hb].
        * apply ih; [cbn [weight] in hw; lia|exact ha]. }
  intros e h; apply (go (S (weight e))); [lia|exact h].
Qed.
Definition boolFrag bins e := match e with
  | EConst c []=>Name_eqb c boolTrueName || Name_eqb c boolFalseName
  | EApp (EApp (EConst c []) a) b=>
      Name_eqb c natBleName && Name_mem c bins && natFrag bins a && natFrag bins b
  | _=>false end.
Theorem bool_typed : forall bins env d g,
  natLitSupported env=true -> NatSlots d g ->
  (forall c, Name_mem c bins=true -> natOpStoredOk env c=true) ->
  LiteralSound.MonoDecl env boolTrueName (EConst boolName []) ->
  LiteralSound.MonoDecl env boolFalseName (EConst boolName []) ->
  forall e, boolFrag bins e=true -> Infer env g (readAt d e) (EConst boolName []).
Proof.
  intros bins env d g hn hslots hp ht hf e h.
  destruct e as [i|i ty|u|c us|f a|A b|A B|A v b|lit|sn i e]; try discriminate.
  - destruct us; [|discriminate]; cbn [boolFrag] in h; apply orb_true_iff in h; destruct h;
      apply Name_eqb_eq in H; subst c; apply LiteralSound.infer_mono; [exact ht|reflexivity|exact hf|reflexivity].
  - destruct f as [j|j ty|u|c us|f b|A b|A B|A v b|lit|sn j e]; try discriminate.
    destruct f as [j|j ty|u|c us|f b'|A b'|A B|A v b'|lit|sn j e]; try discriminate.
    destruct us; [|discriminate]; cbn [boolFrag] in h.
    apply andb_true_iff in h as [h ha]; apply andb_true_iff in h as [h hb]; apply andb_true_iff in h as [hc hm].
    apply Name_eqb_eq in hc; subst c.
    change (Infer env g (app2 natBleName (readAt d b) (readAt d a)) (EConst boolName [])).
    apply NatEquationTyping.binary.
    + exact (NatEquationTyping.pinned_decl env natBleName (hp natBleName hm)).
    + apply nat_typed with (bins:=bins); assumption.
    + apply nat_typed with (bins:=bins); assumption.
Qed.
Definition eqExprAt t a b := EApp (EApp (EApp (EConst eqName [LSucc LZero]) (EConst t [])) a) b.
Theorem eq_typed : forall env g t a b,
  Env_find env eqName=Some BasisSyntax.eqRaw ->
  Infer env g (EConst t []) (ESort (LSucc LZero)) ->
  Infer env g a (EConst t []) -> Infer env g b (EConst t []) ->
  Infer env g (eqExprAt t a b) (ESort LZero).
Proof.
  intros env g t a b he ht ha hb.
  assert (hEq : Infer env g (EConst eqName [LSucc LZero])
    (EForall (ESort (LSucc LZero)) (EForall (EBVar 0) (EForall (EBVar 1) (ESort LZero))))).
  { exact (@Infer_const env g eqName [LSucc LZero] BasisSyntax.eqRaw he eq_refl). }
  assert (hET : Infer env g (EApp (EConst eqName [LSucc LZero]) (EConst t []))
    (EForall (EConst t []) (EForall (EConst t []) (ESort LZero)))).
  { change (Infer env g (EApp (EConst eqName [LSucc LZero]) (EConst t []))
      (inst0 (EForall (EBVar 0) (EForall (EBVar 1) (ESort LZero))) (EConst t []))).
    apply LiteralSound.infer_apply with (A:=ESort (LSucc LZero)); assumption. }
  unfold eqExprAt; change (Infer env g (EApp (EApp (EApp (EConst eqName [LSucc LZero]) (EConst t [])) a) b)
    (inst0 (ESort LZero) b)).
  apply LiteralSound.infer_apply with (A:=EConst t []); [|exact hb].
  change (Infer env g (EApp (EApp (EConst eqName [LSucc LZero]) (EConst t [])) a)
    (inst0 (EForall (EConst t []) (ESort LZero)) a)).
  apply LiteralSound.infer_apply with (A:=EConst t []); assumption.
Qed.
End NatWfTyping.
Print Assumptions NatWfTyping.nat_typed.
Print Assumptions NatWfTyping.eq_typed.
