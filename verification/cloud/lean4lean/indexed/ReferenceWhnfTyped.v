(** Depth-independent checking of arbitrarily long identity chains,
    even when ordinary WHNF runs out of local rounds at every fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import ArrowReader LabelledProgram BottomWorld BottomCompare ReferenceWhnfChain.
From Joint Require BottomInfer BottomCheck BottomSelfPublic BottomSelfBill
  BottomAdmit CrossBase ReferenceWhnf CallReader.

Lemma ordinary n b d : is_eager_reduce_argument (nest n b d)=false.
Proof. destruct d;reflexivity. Qed.

Section Lookup.
Variable env:environment.
Variable n:name.
Variable s:style.
Variable b:Arrows.tree.
Let a:=arr b b.
Hypothesis hit : find_decl n env=Some (ReferenceWhnf.stored s n a).

Lemma next_type G d f :
  infer (S (S f)) env [] (ctx G) (nest n b (S d)) =
  (ty <- infer (S (S f)) env [] (ctx G) (nest n b d) ;;
   ok <- defeq_method (checker (S f) env []) (ctx G) (paint a) ty ;;
   ignored <- require ok TypeMismatch ;; Accept (paint a)).
Proof.
  rewrite !CrossBase.infer_step_eq.
  change (nest n b (S d)) with (EApp (EConst n []) (nest n b d)).
  cbn [infer_step]. rewrite (@ReferenceWhnf.get env n s a hit []).
  assert (hdr : instantiate_levels (decl_params (ReferenceWhnf.stored s n a)) []
    (decl_type (ReferenceWhnf.stored s n a))=EPi NameAnon BDefault (paint a) (paint a))
    by (destruct s;reflexivity).
  cbn [Syntax.bind]. rewrite hdr,CrossBase.whnf_pi. cbn [Syntax.bind].
  unfold application_type_defeq,instantiate. rewrite ordinary,BottomView.subst.
  destruct (infer_step _ _ _ _ _ _ _) as [ty| |];try reflexivity.
  cbn [Syntax.bind]. destruct (defeq_method _ _ _ _) as [[|]| |];reflexivity.
Qed.

Theorem inference G d f :
  infer f env [] (ctx G) (nest n b (S d)) =
  if BottomSelfPublic.bind_fuel b<=?f then Accept (paint a) else Decline OutOfFuel.
Proof.
  unfold BottomSelfPublic.bind_fuel. fold a. pose proof (BottomSelfBill.positive a a).
  destruct f as [|[|f]];[reflexivity| |].
  - rewrite (proj2 (Nat.leb_gt (S (bill a a)) 1) ltac:(lia)).
    rewrite CrossBase.infer_step_eq.
    change (nest n b (S d)) with (EApp (EConst n []) (nest n b d)).
    cbn [infer_step]. now rewrite (@ReferenceWhnf.get env n s a hit []).
  - assert (cmp : defeq_method (checker (S f) env []) (ctx G) (paint a) (paint a) =
        if bill a a<=?S f then Accept true else Decline OutOfFuel)
      by (rewrite <-(proj2 (agrees a a) eq_refl);apply compare).
    change (S (bill a a)<=? S (S f)) with (bill a a<=? S f).
    induction d as [|d ih].
    + rewrite next_type. change (nest n b 0) with (body (ident b)).
      assert (ty : infer (S (S f)) env [] (ctx G) (body (ident b))=Accept (paint a))
        by (rewrite BottomInfer.public;reflexivity).
      rewrite ty. cbn [Syntax.bind]. rewrite cmp. destruct (bill a a<=?S f);reflexivity.
    + rewrite next_type,ih. destruct (bill a a<=?S f);[|reflexivity].
      cbn [Syntax.bind]. now rewrite cmp.
Qed.

Theorem checking G d f :
  check f env [] (ctx G) (nest n b (S d)) (paint a)=
  if BottomSelfPublic.bind_fuel b<=?f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check. rewrite BottomCheck.sort,inference.
  unfold BottomSelfPublic.bind_fuel. fold a. pose proof (BottomSelfBill.positive a a).
  destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S (bill a a)) f);try lia;try reflexivity.
  cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl).
  destruct (Nat.leb_spec (bill a a) f);[reflexivity|lia].
Qed.

Theorem cutoff G d : ReferenceWhnf.opens s=true -> normal_whnf_rounds<=S d ->
  let x:=nest n b (S d) in let f:=BottomSelfPublic.bind_fuel b in
  infer f env [] (ctx G) x=Accept (paint a) /\ check f env [] (ctx G) x (paint a)=Accept tt /\
  forall m, whnf m env [] (ctx G) x=Decline OutOfFuel.
Proof.
  intros open_ tall. cbv zeta. rewrite inference,checking,Nat.leb_refl.
  split;[reflexivity|]. split;[reflexivity|].
  exact (@blocked env n s a b [] (ctx G) hit open_ (S d) tall).
Qed.
End Lookup.

Fixpoint chain n b d :=
  match d with
  | 0 => labelled BottomWorld.B (ident b)
  | S j => VApp (VConst n []) (chain n b j)
  end.

Lemma projection n b k d :
  CallReader.read [] k (nest n b d)=Some (chain n b d).
Proof.
  induction d as [|d ih].
  - exact (emit_read (t:=ident b)
      (BottomWorld.readable [] k) (Nat.lt_0_succ _)).
  - cbn [nest chain CallReader.read]. now rewrite ih.
Qed.

Theorem typed_chain E U G n b d :
  VEnvWF E ->
  VHasType E U G (VConst n []) (A (arr (arr b b) (arr b b))) ->
  VHasType E U G (chain n b d) (A (arr b b)).
Proof.
  intros wf op. induction d as [|d ih].
  - exact (VHasType_lam (BottomWorld.formed wf U G b)
      (@VDF_bvar E U _ _ _ (VLookupZero (A b) G))).
  - rewrite BottomWorld.fork in op. pose proof (VHasType_app op ih) as applied.
    now rewrite BottomWorld.fixed in applied.
Qed.

Print Assumptions ordinary.
Print Assumptions next_type.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions cutoff.
Print Assumptions projection.
Print Assumptions typed_chain.
