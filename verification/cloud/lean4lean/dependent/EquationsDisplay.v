(** A second, dependent interpretation over the pointed model.
    A type A carries a family Ar of pointed types indexed by a : A.
    A function f carries fr, sending x and xr to a point above f(x).
    At a product the displayed code can test the *base* domain and
    fibre graph. This bit has no effect on the base model. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes.
Set Implicit Arguments.

Section Display.
Context {V : Type} `{ST : SetTheory V}.
Variable base test : V -> V -> Prop.

Definition pointFibre (Ar x : V) := decode (app Ar x).
Definition displayed (n : nat) (A Ar : V) : Prop :=
  forall x, x ∈ˢ decode A -> app Ar x ∈ˢ pointedUniverse n.

Definition displaySort (n : nat) : V :=
  lamV (pointedUniverse n)
    (fun A => piCode base A (fun _ => sortCode n)).

Definition displayPiBody (A Ar : V) (B : V -> V) (Br : V -> V -> V) (f : V) :=
  piCode (fun _ _ => test A (graph B (decode A))) A
    (fun x => piCode base (app Ar x)
      (fun xr => app (Br x xr) (app f x))).

Definition displayPi (A Ar : V) (B : V -> V) (Br : V -> V -> V) :=
  lamV (decode (piCode base A B)) (displayPiBody A Ar B Br).

Definition displayLam (A Ar : V) (br : V -> V -> V) :=
  lamV (decode A) (fun x => lamV (pointFibre Ar x) (br x)).

Definition displayApp (fr x xr : V) := app (app fr x) xr.

Lemma decode_pi (obs : V -> V -> Prop) A B :
  decode (piCode obs A B) =
  piV (decode A) (fun x => decode (B x)).
Proof. apply decode_code. Qed.

Lemma pointed_isTy {n} {a : V} (H : a ∈ˢ pointedUniverse n) : IsTy (decode a).
Proof. exact (IsTy_of_mem_typeU (proj1 (in_pointed H))). Qed.

Lemma universe_isTy n : IsTy (pointedUniverse n).
Proof.
  pose proof (pointed_isTy (sort_in n)) as H. unfold sortCode in H.
  now rewrite decode_code in H.
Qed.

Lemma displaySort_decode {n} {A : V} :
  A ∈ˢ pointedUniverse n ->
  pointFibre (displaySort n) A = piV (decode A) (fun _ => pointedUniverse n).
Proof.
  intro H. unfold pointFibre, displaySort. rewrite (app_lamV _ H), decode_pi.
  unfold sortCode. now rewrite decode_code.
Qed.

Lemma displayed_in {n A Ar} :
  A ∈ˢ pointedUniverse n ->
  Ar ∈ˢ pointFibre (displaySort n) A ->
  displayed n A Ar.
Proof.
  intros H Hm. rewrite (displaySort_decode H) in Hm.
  intros x Hx. exact (app_mem_piV Hm Hx).
Qed.

Lemma displaySort_in n :
  displaySort n ∈ˢ pointFibre (displaySort (S n)) (sortCode n).
Proof.
  rewrite (displaySort_decode (sort_in n)).
  unfold sortCode at 1. rewrite decode_code.
  apply lamV_mem.
  - intros A HA. replace (S n) with (imaxNat n (S n)) at 1.
    + apply piCode_in; [exact HA|]. intros x _. apply sort_in.
    + unfold imaxNat. lia.
  - intros. apply universe_isTy.
Qed.

Lemma displayPi_in {u v A Ar B Br} :
  A ∈ˢ pointedUniverse u -> displayed u A Ar ->
  (forall x, x ∈ˢ decode A -> B x ∈ˢ pointedUniverse v) ->
  (forall x, x ∈ˢ decode A -> forall xr, xr ∈ˢ pointFibre Ar x ->
     displayed v (B x) (Br x xr)) ->
  displayPi A Ar B Br ∈ˢ pointFibre (displaySort (imaxNat u v)) (piCode base A B).
Proof.
  intros HA HAr HB HBr. rewrite (displaySort_decode (piCode_in base HA HB)).
  apply lamV_mem; [|intros; apply universe_isTy].
  intros f Hf. rewrite decode_pi in Hf.
  assert (E : imaxNat u v = imaxNat u (imaxNat u v)).
  { destruct v as [|v]; [reflexivity|]. unfold imaxNat.
    destruct (Nat.max u (S v)) eqn:He; lia. }
  rewrite E. apply piCode_in; [exact HA|]. intros x Hx.
  apply piCode_in; [exact (HAr x Hx)|].
  intros xr Hxr. exact (HBr x Hx xr Hxr _ (app_mem_piV Hf Hx)).
Qed.

Lemma displayPi_congr {A Ar B B' Br Br'} :
  (forall x, x ∈ˢ decode A -> B x = B' x) ->
  (forall x, x ∈ˢ decode A -> forall xr, xr ∈ˢ pointFibre Ar x ->
    Br x xr = Br' x xr) ->
  displayPi A Ar B Br = displayPi A Ar B' Br'.
Proof.
  intros HB HBr. unfold displayPi. rewrite (piCode_congr base HB).
  apply lamV_congr. intros f Hf.
  unfold displayPiBody. rewrite (graph_congr HB). apply piCode_congr.
  intros x Hx. apply piCode_congr. intros xr Hxr. now rewrite (HBr x Hx xr Hxr).
Qed.

Lemma displayLam_congr {A Ar b b'} :
  (forall x, x ∈ˢ decode A -> forall xr, xr ∈ˢ pointFibre Ar x ->
    b x xr = b' x xr) ->
  displayLam A Ar b = displayLam A Ar b'.
Proof.
  intro Hb. apply lamV_congr. intros x Hx. apply lamV_congr. exact (Hb x Hx).
Qed.

Lemma displayPi_decode {A Ar B Br f} :
  f ∈ˢ decode (piCode base A B) ->
  pointFibre (displayPi A Ar B Br) f =
  piV (decode A) (fun x => piV (pointFibre Ar x)
    (fun xr => pointFibre (Br x xr) (app f x))).
Proof.
  intro Hf. unfold pointFibre at 1. unfold displayPi.
  rewrite (app_lamV _ Hf). unfold displayPiBody. rewrite decode_pi.
  apply piV_congr. intros x _. apply decode_pi.
Qed.

Lemma displayApp_in {A Ar B Br f fr x xr} :
  f ∈ˢ decode (piCode base A B) ->
  fr ∈ˢ pointFibre (displayPi A Ar B Br) f ->
  x ∈ˢ decode A -> xr ∈ˢ pointFibre Ar x ->
  displayApp fr x xr ∈ˢ pointFibre (Br x xr) (app f x).
Proof.
  intros Hf Hfr Hx Hxr. rewrite (displayPi_decode Hf) in Hfr.
  exact (app_mem_piV (app_mem_piV Hfr Hx) Hxr).
Qed.

Lemma displayLam_in {A Ar B Br b br v} :
  lamV (decode A) b ∈ˢ decode (piCode base A B) ->
  (forall x, x ∈ˢ decode A -> forall xr, xr ∈ˢ pointFibre Ar x ->
     displayed v (B x) (Br x xr)) ->
  (forall x, x ∈ˢ decode A -> forall xr, xr ∈ˢ pointFibre Ar x ->
     br x xr ∈ˢ pointFibre (Br x xr) (b x)) ->
  displayLam A Ar br ∈ˢ pointFibre (displayPi A Ar B Br) (lamV (decode A) b).
Proof.
  intros Hf HBr Hb. rewrite (displayPi_decode Hf).
  rewrite decode_pi in Hf. apply lamV_mem; [|intros; apply IsTy_piV].
  intros x Hx. rewrite (app_lamV b Hx). apply lamV_mem; [exact (Hb x Hx)|].
  intros xr Hxr. apply (pointed_isTy (n:=v)).
  apply (HBr x Hx xr Hxr). pose proof (app_mem_piV Hf Hx) as H.
  now rewrite (app_lamV b Hx) in H.
Qed.

Lemma displayBeta {A Ar b x xr} :
  x ∈ˢ decode A -> xr ∈ˢ pointFibre Ar x ->
  displayApp (displayLam A Ar b) x xr = b x xr.
Proof.
  intros Hx Hxr. unfold displayApp, displayLam.
  rewrite (app_lamV _ Hx). apply app_lamV. exact Hxr.
Qed.

Lemma displayEta {A Ar B Br f fr v} :
  f ∈ˢ decode (piCode base A B) ->
  fr ∈ˢ pointFibre (displayPi A Ar B Br) f ->
  (forall x, x ∈ˢ decode A -> forall xr, xr ∈ˢ pointFibre Ar x ->
     displayed v (B x) (Br x xr)) ->
  displayLam A Ar (displayApp fr) = fr.
Proof.
  intros Hf Hfr HBr. rewrite (displayPi_decode Hf) in Hfr.
  rewrite decode_pi in Hf.
  transitivity (lamV (decode A) (fun x => app fr x)).
  - apply lamV_congr. intros x Hx.
    apply (lamV_eta (app_mem_piV Hfr Hx)). intros xr Hxr.
    exact (pointed_isTy (HBr x Hx xr Hxr _ (app_mem_piV Hf Hx))).
  - apply (lamV_eta Hfr). intros x _. apply IsTy_piV.
Qed.

Lemma displayPi_test {A Ar B Br A' Ar' B' Br' f} :
  f ∈ˢ decode (piCode base A B) ->
  piCode base A B = piCode base A' B' ->
  displayPi A Ar B Br = displayPi A' Ar' B' Br' ->
  (test A (graph B (decode A)) <-> test A' (graph B' (decode A'))).
Proof.
  intros Hf E E'. apply (f_equal (fun g => app g f)) in E'.
  cbn beta in E'. unfold displayPi in E'. rewrite (app_lamV _ Hf) in E'.
  rewrite E in Hf. rewrite (app_lamV _ Hf) in E'.
  apply (f_equal codeTag) in E'. unfold displayPiBody, piCode in E'.
  rewrite !tag_code in E'.
  split; intro H;
    match goal with |- ?P => destruct (classic_em P) as [H'|H']; [exact H'|] end;
    rewrite (iteV_true _ _ H), (iteV_false _ _ H') in E';
    exfalso; apply unitSet_ne_empty; auto.
Qed.
End Display.
Print Assumptions displayPi_in.
Print Assumptions displayLam_in.
Print Assumptions displayApp_in.
Print Assumptions displayEta.
Print Assumptions displayPi_test.
