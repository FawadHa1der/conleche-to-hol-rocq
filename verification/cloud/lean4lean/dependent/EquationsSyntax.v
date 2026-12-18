(** Syntactic base for the displayed model.
    The ambient context D stays fixed. Index a displayed type by raw
    D-terms, and require its fibres to respect typed equality in D.
    No quotient operation, reification theorem or unique typing is used. *)
From Stdlib Require Import List Arith.PeanoNat micromega.Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes EquationsEval EquationsDisplay
  NestCodes NestUnquote NestFamily NestPi StratProbe.
Import ListNotations.
Set Implicit Arguments.

Section Syntax.
Context {V : Type} `{ST : SetTheory V}.
Variable dec : forall P : Prop, {P} + {~ P}.
Variable U : nat.
Variable D : list VExpr.
Local Abbreviation J := (VIsDefEq venv_empty U D).
Local Abbreviation Has := (VHasType venv_empty U D).
Local Abbreviation readTerm := (@unquoteExpr V ST dec).
Local Abbreviation writeTerm := (@quoteExpr V ST).

Definition raw (A : VExpr) : V :=
  sep (typeU 1) (fun x => exists a, x = writeTerm a /\ Has a A).
Definition same (A : VExpr) (x y : V) := J (readTerm x) (readTerm y) A.
Definition fibre (ar : V) (a : VExpr) := famGet ar (writeTerm a).
Definition instanceOf (a : VExpr) (ar c : V) :=
  c ∈ˢ decode (fibre ar a).

Lemma raw_intro {A a} : Has a A -> writeTerm a ∈ˢ raw A.
Proof.
  intro H. apply mem_sep. split; [apply quoteExpr_small|]. now exists a.
Qed.

Lemma raw_inv {A x} : x ∈ˢ raw A -> exists a, x = writeTerm a /\ Has a A.
Proof. unfold raw. rewrite mem_sep. tauto. Qed.

Lemma raw_small A : raw A ∈ˢ univ 2.
Proof.
  apply sep_mem_univ. exact (mem_univ_of_mem_typeU (typeU_mem_typeU_succ 1)).
Qed.

Lemma raw_congr {A B u} (H : J A B (VSort u)) : raw A = raw B.
Proof.
  apply ext. intros x. split; intro Hx; destruct (raw_inv Hx) as [a [-> Ha]];
    apply raw_intro.
  - exact (VDF_defeqDF H Ha).
  - exact (VDF_defeqDF (VDF_symm H) Ha).
Qed.

Lemma same_congr {A B u} (H : J A B (VSort u)) x y :
  same A x y <-> same B x y.
Proof.
  split; intro Hxy.
  - exact (VDF_defeqDF H Hxy).
  - exact (VDF_defeqDF (VDF_symm H) Hxy).
Qed.

Lemma same_quote {A x y} :
  same A (writeTerm x) (writeTerm y) <-> J x y A.
Proof. unfold same. now rewrite !unquoteExpr_quoteExpr. Qed.

Definition valueLevel (u : VLevel) := vlevel_eval [] u.

Definition familyAt (A : VExpr) n := famUniverse n (raw A) (same A).

Definition asType (n : nat) (A : VExpr) :=
  pointCode empty (familyAt A n) (famCode False (raw A) (fun _ => truthCode)).

Lemma asType_in n A : asType n A ∈ˢ pointedUniverse (S (S (S n))).
Proof.
  apply code_in; [apply empty_mem_univ| | | |discriminate].
  - apply famUniverse_intro. apply raw_small.
  - right. apply famUniverse_strict.
  - apply famUniverse_point.
Qed.

Lemma asType_congr {A A' u} (H : J A A' (VSort u)) n :
  asType n A = asType n A'.
Proof.
  unfold asType, familyAt. rewrite (raw_congr H).
  rewrite (famUniverse_congr (n:=n) (X:=raw A') (same_congr H)). reflexivity.
Qed.

Definition syntaxSort (u : VLevel) : V :=
  famCode False (raw (VSort u)) (fun x => asType (valueLevel u) (readTerm x)).

Lemma syntaxSort_congr {u v} :
  J (VSort u) (VSort v) (VSort (VLSucc u)) ->
  vlevel_equiv u v -> syntaxSort u = syntaxSort v.
Proof.
  intros H E. unfold syntaxSort, valueLevel. now rewrite (E []), (raw_congr H).
Qed.

Lemma syntaxSort_decode {A u} (HA : Has A (VSort u)) :
  decode (fibre (syntaxSort u) A) = familyAt A (valueLevel u).
Proof.
  unfold fibre, syntaxSort. rewrite (famGet_code (raw_intro HA)).
  rewrite unquoteExpr_quoteExpr. apply decode_code.
Qed.

Lemma syntaxSort_in u :
  syntaxSort u ∈ˢ familyAt (VSort u) (S (valueLevel u)).
Proof.
  apply famCode_in.
  - intros x Hx. split; [apply asType_in|discriminate].
  - intros x y _ _ Hxy. exact (asType_congr Hxy _).
Qed.

Lemma family_fibre {A n ar a} :
  ar ∈ˢ familyAt A n -> Has a A ->
  fibre ar a ∈ˢ pointedUniverse (S (S n)) /\
  (n = 0 -> decode (fibre ar a) ∈ˢ univ 0).
Proof.
  intros H Ha. exact (proj1 (in_fam H) _ (raw_intro Ha)).
Qed.

Lemma family_congr {A n ar a b} :
  ar ∈ˢ familyAt A n -> J a b A -> fibre ar a = fibre ar b.
Proof.
  intros H Hab. exact (proj2 (in_fam H) _ _ (raw_intro (VIsDefEq_refl_l Hab))
    (raw_intro (VIsDefEq_refl_r Hab)) (proj2 same_quote Hab)).
Qed.

Variable test : PiProbe U D.

Definition syntaxInner (A : VExpr) (ar : V) (br : VExpr -> V -> V)
    (f a : VExpr) :=
  piCode (fun _ _ => False) (fibre ar a)
    (fun xr => fibre (br a xr) (VApp f a)).

Definition syntaxSection (A : VExpr) (ar : V) (br : VExpr -> V -> V)
    (f : VExpr) :=
  respPi (raw A) (same A) (fun x => syntaxInner A ar br f (readTerm x)).

Definition syntaxPi (A B : VExpr) (ar : V) (br : VExpr -> V -> V) :=
  famCode (probe test A B) (raw (VForallE A B))
    (fun f => syntaxSection A ar br (readTerm f)).

Definition syntaxLam (A : VExpr) (ar : V) (br : VExpr -> V -> V) :=
  lamV (raw A) (fun x => lamV (decode (fibre ar (readTerm x))) (br (readTerm x))).

Definition syntaxApp (fr : V) (x : VExpr) (xr : V) := app (app fr (writeTerm x)) xr.

Lemma syntaxLam_congr {A A' u ar ar' b b'} :
  J A A' (VSort u) -> ar = ar' ->
  (forall x, Has x A -> forall xr, instanceOf x ar xr -> b x xr = b' x xr) ->
  syntaxLam A ar b = syntaxLam A' ar' b'.
Proof.
  intros H <- Hb. unfold syntaxLam. rewrite <- (raw_congr H).
  apply lamV_congr. intros x Hx. destruct (raw_inv Hx) as [a [-> Ha]].
  rewrite unquoteExpr_quoteExpr. apply lamV_congr. exact (Hb a Ha).
Qed.

Lemma syntaxPi_congr {A A' B B' u v ar ar' b b'} :
  VCtxWF venv_empty U D ->
  J A A' (VSort u) ->
  VIsDefEq venv_empty U (A :: D) B B' (VSort v) -> ar = ar' ->
  (forall x, Has x A -> forall xr, instanceOf x ar xr -> b x xr = b' x xr) ->
  syntaxPi A B ar b = syntaxPi A' B' ar' b'.
Proof.
  intros HD HA HB <- Hb. unfold syntaxPi.
  rewrite <- (raw_congr (VDF_forallEDF HA HB)).
  apply famCode_congr.
  - apply (probe_congr test); [exact HD |now exists u|now exists v].
  - intros f _. unfold syntaxSection. rewrite <- (raw_congr HA).
    apply respPi_congr; [exact (same_congr HA)|].
    intros x Hx. destruct (raw_inv Hx) as [a [-> Ha]].
    rewrite unquoteExpr_quoteExpr. apply piCode_congr.
    intros xr Hxr. now rewrite (Hb a Ha xr Hxr).
Qed.

Lemma syntaxBeta {A ar b x xr} : Has x A -> instanceOf x ar xr ->
  syntaxApp (syntaxLam A ar b) x xr = b x xr.
Proof.
  intros Hx Hxr. unfold syntaxApp, syntaxLam.
  rewrite (app_lamV _ (raw_intro Hx)), unquoteExpr_quoteExpr.
  exact (app_lamV (b x) Hxr).
Qed.

Lemma syntaxPi_decode {A B ar br f} : Has f (VForallE A B) ->
  decode (fibre (syntaxPi A B ar br) f) =
  sep (piV (raw A) (fun x => decode (syntaxInner A ar br f (readTerm x))))
      (resp (same A) (raw A)).
Proof.
  intro Hf. unfold fibre at 1. unfold syntaxPi. rewrite (famGet_code (raw_intro Hf)).
  rewrite unquoteExpr_quoteExpr. apply decode_code.
Qed.

Lemma syntaxApp_in {A B ar br f fr x xr} :
  Has f (VForallE A B) -> instanceOf f (syntaxPi A B ar br) fr ->
  Has x A -> instanceOf x ar xr ->
  instanceOf (VApp f x) (br x xr) (syntaxApp fr x xr).
Proof.
  intros Hf Hfr Hx Hxr. unfold instanceOf in Hfr.
  rewrite (syntaxPi_decode Hf), mem_sep in Hfr.
  pose proof (app_mem_piV (proj1 Hfr) (raw_intro Hx)) as Ha.
  cbn beta in Ha. rewrite unquoteExpr_quoteExpr in Ha. unfold syntaxInner in Ha.
  rewrite decode_pi in Ha. exact (app_mem_piV Ha Hxr).
Qed.

Lemma syntaxApp_congr {A B ar br f fr x y xr} :
  Has f (VForallE A B) -> instanceOf f (syntaxPi A B ar br) fr ->
  J x y A ->
  syntaxApp fr x xr = syntaxApp fr y xr.
Proof.
  intros Hf Hfr Hxy. unfold instanceOf in Hfr.
  rewrite (syntaxPi_decode Hf), mem_sep in Hfr.
  unfold syntaxApp. rewrite (proj2 Hfr _ _ (raw_intro (VIsDefEq_refl_l Hxy))
    (raw_intro (VIsDefEq_refl_r Hxy)) (proj2 same_quote Hxy)). reflexivity.
Qed.

(** The inner product can be impredicative even though the codes
    themselves live two levels up. In that case membership in Prop
    concerns the decoded sets only. *)
Lemma syntaxInner_in {A ar br f a u v} :
  fibre ar a ∈ˢ pointedUniverse (S (S u)) ->
  (forall xr, instanceOf a ar xr ->
    fibre (br a xr) (VApp f a) ∈ˢ pointedUniverse (S (S v)) /\
    (v = 0 -> decode (fibre (br a xr) (VApp f a)) ∈ˢ univ 0)) ->
  syntaxInner A ar br f a ∈ˢ pointedUniverse (S (S (imaxNat u v))) /\
    (imaxNat u v = 0 -> decode (syntaxInner A ar br f a) ∈ˢ univ 0).
Proof.
  intros HA HB. unfold syntaxInner. destruct v as [|v].
  - assert (Hp : isPropFibres (decode (fibre ar a))
      (fun xr => decode (fibre (br a xr) (VApp f a)))).
    { intros xr Hxr. exact (proj2 (HB xr Hxr) eq_refl). }
    split.
    + apply code_in.
      * rewrite (iteV_false _ _ (fun p : False => p)). apply empty_mem_univ.
      * rewrite (piV_true Hp). apply (univ_mono (m:=0)); [lia|apply truthVal_mem_univ_zero].
      * apply IsTy_piV.
      * apply lamV_mem.
        -- intros xr Hxr. exact (proj1 (proj2 (in_pointed (proj1 (HB xr Hxr))))).
        -- intros xr Hxr. exact (pointed_isTy (proj1 (HB xr Hxr))).
      * discriminate.
    + intros _. rewrite decode_pi, (piV_true Hp). apply truthVal_mem_univ_zero.
  - split; [|unfold imaxNat; lia].
    exact (piCode_in _ HA (fun x Hx => proj1 (HB x Hx))).
Qed.

Definition validBody (A B : VExpr) (ar : V) (br : VExpr -> V -> V) v :=
  forall x y, J x y A -> forall xr, instanceOf x ar xr ->
    br x xr = br y xr /\ br x xr ∈ˢ familyAt (vinst0 B x) v.

Lemma syntaxPi_in {A B ar br u v} :
  ar ∈ˢ familyAt A u -> validBody A B ar br v ->
  syntaxPi A B ar br ∈ˢ familyAt (VForallE A B) (imaxNat u v).
Proof.
  intros HA HB. apply famCode_in.
  - intros z Hz. destruct (raw_inv Hz) as [f [-> Hf]]. rewrite unquoteExpr_quoteExpr.
    assert (Hin : forall x, Has x A ->
        syntaxInner A ar br f x ∈ˢ pointedUniverse (S (S (imaxNat u v))) /\
        (imaxNat u v = 0 -> decode (syntaxInner A ar br f x) ∈ˢ univ 0)).
    { intros x Hx. apply syntaxInner_in.
      - exact (proj1 (family_fibre HA Hx)).
      - intros xr Hxr. exact (family_fibre (proj2 (HB _ _ Hx xr Hxr)) (VDF_appDF Hf Hx)). }
    split.
    + apply respPi_in.
      * apply (univ_mono (m:=2)); [lia|apply raw_small].
      * intros x Hx. destruct (raw_inv Hx) as [a [-> Ha]].
        rewrite unquoteExpr_quoteExpr. exact (proj1 (Hin a Ha)).
      * intros x y Hx Hy Hxy. destruct (raw_inv Hx) as [a [-> Ha]].
        destruct (raw_inv Hy) as [b [-> Hb]]. pose proof (proj1 same_quote Hxy) as Hxy2. clear Hxy. rename Hxy2 into Hxy.
        rewrite !unquoteExpr_quoteExpr. unfold syntaxInner.
        rewrite <- (family_congr HA Hxy). apply piCode_congr.
        intros xr Hxr. destruct (HB _ _ Hxy xr Hxr) as [E Hr].
        rewrite <- E. exact (family_congr Hr (VDF_appDF Hf Hxy)).
    + intro E. apply respPi_prop. intros x Hx.
      destruct (raw_inv Hx) as [a [-> Ha]]. rewrite unquoteExpr_quoteExpr.
      exact (proj2 (Hin a Ha) E).
  - intros x y Hx Hy Hxy. unfold syntaxSection. apply respPi_congr; [tauto|].
    intros z Hz. destruct (raw_inv Hz) as [a [-> Ha]]. rewrite unquoteExpr_quoteExpr.
    apply piCode_congr. intros xr Hxr.
    exact (family_congr (proj2 (HB _ _ Ha xr Hxr)) (VDF_appDF Hxy Ha)).
Qed.

Lemma syntaxLam_in {A B ar br b br' u v} :
  VHasType venv_empty U (A :: D) b B ->
  Has (VLam A b) (VForallE A B) ->
  ar ∈ˢ familyAt A u -> validBody A B ar br v ->
  (forall x y, J x y A -> forall xr, instanceOf x ar xr ->
    br' x xr = br' y xr /\ instanceOf (vinst0 b x) (br x xr) (br' x xr)) ->
  instanceOf (VLam A b) (syntaxPi A B ar br) (syntaxLam A ar br').
Proof.
  intros Hb Hf HA HB Hbr. unfold instanceOf at 1.
  rewrite (syntaxPi_decode Hf), mem_sep. split.
  - apply lamV_mem.
    + intros x Hx. destruct (raw_inv Hx) as [a [-> Ha]]. rewrite unquoteExpr_quoteExpr.
      unfold syntaxInner. rewrite decode_pi. apply lamV_mem.
      * intros xr Hxr. pose proof (proj2 (HB _ _ Ha xr Hxr)) as Hr.
        rewrite (family_congr Hr (VDF_beta Hb Ha)).
        exact (proj2 (Hbr _ _ Ha xr Hxr)).
      * intros xr Hxr. exact (pointed_isTy (proj1 (family_fibre
          (proj2 (HB _ _ Ha xr Hxr)) (VDF_appDF Hf Ha)))).
    + intros x _. unfold syntaxInner. rewrite decode_pi. apply IsTy_piV.
  - intros x y Hx Hy Hxy. unfold syntaxLam. rewrite (app_lamV _ Hx), (app_lamV _ Hy).
    rewrite <- (family_congr HA Hxy). apply lamV_congr.
    intros xr Hxr. exact (proj1 (Hbr _ _ Hxy xr Hxr)).
Qed.

Lemma syntaxEta {A B ar br f fr v} :
  Has f (VForallE A B) -> instanceOf f (syntaxPi A B ar br) fr ->
  validBody A B ar br v ->
  syntaxLam A ar (syntaxApp fr) = fr.
Proof.
  intros Hf Hfr HB. unfold instanceOf in Hfr.
  rewrite (syntaxPi_decode Hf), mem_sep in Hfr.
  transitivity (lamV (raw A) (fun x => app fr x)).
  - apply lamV_congr. intros x Hx.
    pose proof (app_mem_piV (proj1 Hfr) Hx) as Hfx.
    destruct (raw_inv Hx) as [a [-> Ha]]. cbn beta in Hfx.
    rewrite unquoteExpr_quoteExpr in Hfx |- *. unfold syntaxInner in Hfx.
    rewrite decode_pi in Hfx. apply (lamV_eta Hfx).
    intros xr Hxr. exact (pointed_isTy (proj1 (family_fibre
          (proj2 (HB _ _ Ha xr Hxr)) (VDF_appDF Hf Ha)))).
  - apply (lamV_eta (proj1 Hfr)). intros x _. unfold syntaxInner.
    rewrite decode_pi. apply IsTy_piV.
Qed.
End Syntax.
Print Assumptions syntaxSort_in.
Print Assumptions syntaxPi_congr.
Print Assumptions syntaxPi_in.
Print Assumptions syntaxApp_in.
Print Assumptions syntaxLam_in.
Print Assumptions syntaxEta.
