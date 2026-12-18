(** Type synthesis with validation, including on untyped inputs.

    The empty signature has no constants. Universe parameters and
    de Bruijn indices are checked against the supplied bounds. Only
    weak-head evaluation and conversion are fuelled. Recursion over
    source expressions is structural. *)
From Stdlib Require Import List Arith.PeanoNat Lia Bool.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
From Joint Require Import NestRun NestAsSort StratDecSpec EquationsProof.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** [None] is timeout, [Some None] rejects, [Some (Some x)] returns x.
    In particular failure to find a head within fuel is never treated
    as a type error. *)
Definition Answer (A : Type) := option (option A).
Definition respond {A : Type} (x : A) : Answer A := Some (Some x).
Definition reject {A : Type} : Answer A := Some None.
Definition continueWith {A B : Type} (a : Answer A) (k : A -> Answer B) : Answer B :=
  match a with
  | Some (Some x) => k x
  | Some None => reject
  | None => None
  end.

Fixpoint levelScoped (U : nat) (u : VLevel) : bool :=
  match u with
  | VLZero => true
  | VLSucc l => levelScoped U l
  | VLMax l r | VLIMax l r => levelScoped U l && levelScoped U r
  | VLParam i => i <? U
  end.

Lemma levelScoped_iff U u : levelScoped U u = true <-> vlevel_wf U u.
Proof.
  induction u; cbn [levelScoped vlevel_wf]; try tauto.
  - now rewrite andb_true_iff, IHu1, IHu2.
  - now rewrite andb_true_iff, IHu1, IHu2.
  - apply Nat.ltb_lt.
Qed.

Definition checkApplication (c : CompareFn) (n : nat) (G : list VExpr)
    (F T a : VExpr) : Answer VExpr :=
  match headRun n F with
  | None => None
  | Some (VForallE A B) =>
      match c n G T A with
      | Some true => respond (vinst0 B a)
      | Some false => reject
      | None => None
      end
  | Some _ => reject
  end.

Fixpoint checkedInfer (c : CompareFn) (n U : nat) (G : list VExpr) (x : VExpr)
    : Answer VExpr :=
  match x with
  | VBVar i => Some (vlookup_fn G i)
  | VSort u => if levelScoped U u then respond (VSort (VLSucc u)) else reject
  | VConst _ _ => reject
  | VApp f a =>
      continueWith (checkedInfer c n U G f) (fun F =>
      continueWith (checkedInfer c n U G a) (fun T =>
      checkApplication c n G F T a))
  | VLam A b =>
      continueWith (checkedInfer c n U G A) (fun X =>
      continueWith (checkSortHead n X) (fun _ =>
      continueWith (checkedInfer c n U (A :: G) b) (fun B =>
      respond (VForallE A B))))
  | VForallE A B =>
      continueWith (checkedInfer c n U G A) (fun X =>
      continueWith (checkSortHead n X) (fun u =>
      continueWith (checkedInfer c n U (A :: G) B) (fun Y =>
      continueWith (checkSortHead n Y) (fun v =>
      respond (VSort (VLIMax u v))))))
  end.

Definition checkedAsType c n U G x :=
  continueWith (checkedInfer c n U G x) (checkSortHead n).

Definition CompareStable (c : CompareFn) : Prop :=
  forall n m G x y b, c n G x y = Some b -> n <= m -> c m G x y = Some b.

Definition CompareCorrect (c : CompareFn) : Prop :=
  forall U G x y, VCtxWF venv_empty U G ->
    VExprWF venv_empty U G x -> VExprWF venv_empty U G y ->
    Settles (fun n => c n G x y) (VIsDefEqU venv_empty U G x y).

Definition Above {X : Type} (a b : option X) :=
  forall x, a = Some x -> b = Some x.

Lemma above_same {X} {a : option X} : Above a a.
Proof. now intros x h. Qed.

Lemma above_continue {A B} {a b : Answer A} {f g : A -> Answer B} :
  Above a b -> (forall x, Above (f x) (g x)) ->
  Above (continueWith a f) (continueWith b g).
Proof.
  intros h k. destruct a as [[x|]|]; [rewrite (h _ eq_refl); apply k|
    rewrite (h _ eq_refl); apply above_same|intros p e; discriminate].
Qed.

Lemma checkSortHead_stable {n m} (T : VExpr) :
  n <= m -> Above (checkSortHead n T) (checkSortHead m T).
Proof.
  intro le. unfold checkSortHead. destruct (headRun n T) as [Y|] eqn:e.
  - rewrite (headRun_mono e le). apply above_same.
  - intros p h. discriminate.
Qed.

Section Monotonicity.
Context {c : CompareFn} (stable : CompareStable c).

Lemma checkApplication_stable {n m G F T a} :
  n <= m -> Above (checkApplication c n G F T a) (checkApplication c m G F T a).
Proof.
  intro le. unfold checkApplication. destruct (headRun n F) as [Y|] eqn:e.
  - rewrite (headRun_mono e le). destruct Y as [| | | | |A B]; try apply above_same.
    destruct (c n G T A) as [b|] eqn:h; [|intros p k; discriminate].
    rewrite (stable h le). apply above_same.
  - intros p h. discriminate.
Qed.

Theorem checkedInfer_stable {n m U G x} : n <= m ->
  Above (checkedInfer c n U G x) (checkedInfer c m U G x).
Proof.
  intro le. revert G. induction x as [i|u|c' ls|f ih a ia|A ih b ib|A ih B ib];
    intro G; cbn [checkedInfer]; try apply above_same.
  - apply above_continue; [apply ih|]. intros F. apply above_continue;
      [apply ia|intros T; now apply checkApplication_stable].
  - apply above_continue; [apply ih|]. intros X. apply above_continue;
      [now apply checkSortHead_stable|]. intros u. apply above_continue;
      [apply ib|intros B; apply above_same].
  - apply above_continue; [apply ih|]. intros X. apply above_continue;
      [now apply checkSortHead_stable|]. intros u. apply above_continue;
      [apply ib|]. intros Y. apply above_continue;
      [now apply checkSortHead_stable|intros v; apply above_same].
Qed.

Theorem checkedAsType_stable {n m U G x} : n <= m ->
  Above (checkedAsType c n U G x) (checkedAsType c m U G x).
Proof.
  intros le. apply above_continue; [now apply checkedInfer_stable|].
  intro. now apply checkSortHead_stable.
Qed.
End Monotonicity.

(** A stable time bound is quantified once per input. *)
Definition Decides {A} (r : nat -> Answer A) (yes : A -> Prop) (no : Prop) : Prop :=
  exists o k, (match o with Some a => yes a | None => no end) /\
              forall n, k <= n -> r n = Some o.

Lemma decides_respond {A} {yes : A -> Prop} {no : Prop} {a} :
  yes a -> Decides (fun _ => respond a) yes no.
Proof. intro h. exists (Some a), 0. split; [exact h|reflexivity]. Qed.

Lemma decides_reject {A} {yes : A -> Prop} {no : Prop} :
  no -> Decides (fun _ => reject) yes no.
Proof. intro h. exists None, 0. split; [exact h|reflexivity]. Qed.

Lemma decides_continue {A B} {r : nat -> Answer A} {k : nat -> A -> Answer B}
    {yes : A -> Prop} {no : Prop} {good : B -> Prop} {bad : Prop} :
  Decides r yes no -> (no -> bad) ->
  (forall a, yes a -> Decides (fun n => k n a) good bad) ->
  Decides (fun n => continueWith (r n) (k n)) good bad.
Proof.
  intros [[a|] [i [h t]]] err next.
  - destruct (next _ h) as [b [j [q s]]]. exists b, (Nat.max i j). split; [exact q|].
    intros n hn. rewrite (t n ltac:(lia)). exact (s n ltac:(lia)).
  - exists None, i. split; [exact (err h)|].
    intros n hn. now rewrite (t n hn).
Qed.

Print Assumptions levelScoped_iff.
Print Assumptions checkedInfer_stable.
Print Assumptions decides_continue.
