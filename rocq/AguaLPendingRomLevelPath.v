(** Track a valid and physically observed level graph below an arbitrary
    reader with its exact argument vector.
    Adapted from AguaLPendingPinLevelPath. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingRomTrees
  AguaLPendingPinWatch AguaLPendingRomReadLevel
  AguaCheckerSourceProgram AguaLPendingPinAnon AguaCheckerSourcePart045
  AguaLPendingPinLevelPath.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingRomTrees
  AguaLPendingPinWatch AguaLPendingRomReadLevel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomLevelPath.
Local Notation P := AguaCheckerSourceProgram.

Inductive Guard : string -> mem -> list word -> Prop :=
| Other : forall f m xs, AguaLPendingPinLevelPath.passive f = true -> Guard f m xs
| Reader : forall f m xs, reader f = true -> Live m -> Guard f m xs
| Level : forall m xs, Live m -> Guard "rom_level" m xs
| Succ : forall m a, Value m a -> Guard "intern_succ" m [a]
| Both : forall f m a b, AguaLPendingPinLevelPath.pairName f -> Pair m a b -> Guard f m [a;b]
| Unary : forall m xs, (forall a j, xs = [W 0;a;j] -> Value m a) -> Guard "succ_push" m xs
| BinaryPush : forall f m xs, AguaLPendingPinLevelPath.pairPush f ->
    (forall a b j, xs = [W 0;a;b;j] -> Pair m a b) -> Guard f m xs.

Local Opaque AguaCheckerSourceProgram invoke exec U W.
Fixpoint Scope (k:nat) c (s:state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => AguaLPendingPinLevelPath.silent a = true
  | Call _ f args => forall xs, evalArgs args s = Ok xs -> Guard f (heap s) xs
  | _ => True
  end.

Lemma trivial_scope k c s : AguaLPendingPinLevelPath.silent c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Safe; cbn [AguaLPendingPinLevelPath.silent] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ A)|intros mid _;exact (IHb _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A) (IHb _ B)).
  - exact Safe.
  - intros values _. exact (Other _ _ _ Safe).
Qed.

Lemma live_scope k c s : AguaLPendingPinLevelPath.flat c = true -> checkStmt true c = true ->
  Live (heap s) -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Shape Safe Now; cbn [AguaLPendingPinLevelPath.flat] in Shape; cbn [checkStmt] in Safe;
    cbn [Scope]; try exact I; try discriminate Shape.
  - apply andb_true_iff in Shape as [A B]. apply andb_true_iff in Safe as [C D].
    split; [exact (IHa _ A C Now)|].
    intros mid Prefix. exact (IHb _ B D (preserve _ _ _ _ _ C Prefix Now)).
  - apply andb_true_iff in Shape as [A B]. apply andb_true_iff in Safe as [C D].
    exact (conj (IHa _ A C Now) (IHb _ B D Now)).
  - intros values _. apply orb_true_iff in Safe as [Free|Special].
    + apply orb_true_iff in Free as [Quiet|Read].
      * apply Other. unfold AguaLPendingPinLevelPath.passive. rewrite Quiet. reflexivity.
      * exact (Reader _ _ _ Read Now).
    + apply orb_true_iff in Special as [Put|Read].
      * apply andb_true_iff in Put as [Name _]. apply String.eqb_eq in Name. subst f.
        apply Other. reflexivity.
      * apply andb_true_iff in Read as [_ Name]. apply String.eqb_eq in Name. subst f.
        exact (Level _ _ Now).
Qed.

Lemma rom k s : Live (heap s) -> Scope k (body AguaCheckerSourceFn1451) s.
Proof.
  intros Good. cbn [body AguaCheckerSourceFn1451].
  split; [exact I|]. intros start Load.
  pose proof (preserve k (Assign 1 (Ld8 244 (Var 0))) s Normal start eq_refl Load Good) as Begun.
  split; [apply trivial_scope;reflexivity|].
  intros next Zero. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Zero eq_refl) as Back. subst next.
  split; [apply trivial_scope;reflexivity|].
  intros next Param. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Param eq_refl) as Back. subst next.
  split; [intros xs _;exact (Level _ _ Begun)|].
  intros x GetA. destruct Begun as [g ReadyG].
  destruct (first _ _ _ _ _ (read k) ReadyG GetA) as (ga & ReadyA & _ & A).
  split.
  { split; [|exact I]. split; [|intros;apply trivial_scope;reflexivity].
    intros xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    apply Succ. exists ga. exact (conj ReadyA A). }
  intros next SuccCase. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ SuccCase eq_refl) as Back. subst next.
  split; [intros xs _;apply Level;exists ga;exact ReadyA|].
  intros y GetB.
  destruct (second _ _ _ _ _ (read k) ReadyA A GetB) as (gb & ReadyB & _ & A' & B).
  split.
  { split; [|exact I]. split; [|intros;apply trivial_scope;reflexivity].
    intros xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    apply Both; [left;reflexivity|]. exists gb. exact (conj ReadyB (conj A' B)). }
  intros next MaxCase. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ MaxCase eq_refl) as Back. subst next.
  split; [apply trivial_scope;reflexivity|].
  intros next StopCase. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ StopCase eq_refl) as Back. subst next.
  split; [|intros;apply trivial_scope;reflexivity].
  intros xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
  apply Both; [right;reflexivity|]. exists gb. exact (conj ReadyB (conj A' B)).
Qed.

Definition Bodies := forall f fd k m xs,
  Guard f m xs -> lookup P f = Some fd -> Scope k (body fd) (State m (localsInit xs)).
Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scope k c s end.

Theorem restrict root fuel actual initial owner n c s :
  Bodies -> Guard root initial actual -> Reach root fuel actual initial owner n c s -> AtFuel n c s.
Proof.
  intros Support Start Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH GuardStep|owner k test a s Path IH GuardStep
    |owner k test a s mid Path IH GuardStep Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    exact (Support root fd k initial actual Start Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (trivial_scope k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (Support f fd j (heap s) values (IH values Args) Lookup).
Qed.

End AguaLPendingRomLevelPath.
Print Assumptions AguaLPendingRomLevelPath.rom AguaLPendingRomLevelPath.restrict.
