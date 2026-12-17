(** Ten direct writers read the active cursor, shift it into a local
    and use that local at every pool store. The checker syntax plus
    the verified local-write set identify the tier even inside loops. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaMemory AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceCopies AguaLPendingSliceDirect
  AguaLPendingSliceScratch AguaLPendingSlicePoolTier AguaLPendingTempListAfterHigh
  AguaCheckerSourcePart032 AguaCheckerSourcePart033 AguaCheckerSourcePart034
  AguaCheckerSourcePart035 AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaMemory AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceCopies.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterTagged.
Local Notation P := AguaCheckerSourceProgram.
Local Notation tag := AguaLPendingSlicePoolTier.tag.
Local Notation load := AguaLPendingSliceDirect.load.
Definition selected owner := existsb (String.eqb owner)
  ["nat_add";"nat_sub";"nat_divmod";"nat_land";"nat_lor";
   "nat_mul";"nat_shl";"nat_shr";"nat_xor";"str_ls1"].
Fixpoint tagged (j:nat) c :=
  match c with
  | Seq a b | Ite _ a b => tagged j a && tagged j b
  | While _ a => tagged j a
  | St64T _ e _ _ => match e with Var x => Nat.eqb j x | _ => false end
  | _ => true
  end.
Definition shift x j := Assign j (Binary BShr (Var x) (Const (W 40))).
Definition Header c := exists x j tail,
  c = Seq (load x) (Seq (shift x j) tail) /\
  tagged j tail = true /\ unwritten j tail = true.
Lemma scratch owner : selected owner = true -> AguaLPendingSliceScratch.outside owner = false.
Proof.
  unfold selected. intro Pick. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;reflexivity.
Qed.
Local Ltac identify fn parameter H :=
  change (Some fn = Some parameter) in H; injection H as Eq; subst parameter;
  unfold Header,AguaLPendingSliceDirect.load,shift; do 3 eexists; split;[reflexivity|split;reflexivity].
Lemma headers name fd : selected name = true -> lookup P name = Some fd -> Header (body fd).
Proof.
  unfold selected. intros Pick Find. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - identify AguaCheckerSourceFn1054 fd Find.
  - identify AguaCheckerSourceFn1118 fd Find.
  - identify AguaCheckerSourceFn1065 fd Find.
  - identify AguaCheckerSourceFn1080 fd Find.
  - identify AguaCheckerSourceFn1085 fd Find.
  - identify AguaCheckerSourceFn1089 fd Find.
  - identify AguaCheckerSourceFn1114 fd Find.
  - identify AguaCheckerSourceFn1116 fd Find.
  - identify AguaCheckerSourceFn1124 fd Find.
  - identify AguaCheckerSourceFn1549 fd Find.
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke poolTier poolTop.
Definition Held j c s := tagged j c = true /\ unwritten j c = true /\ locals s j = W 1.
Lemma keep k j c s t : Held j c s ->
  step P (exec P k) c s = Ok (Normal,t) -> locals t j = W 1.
Proof.
  intros [_ [No Before]] Run.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  rewrite (post_locals Post j (AguaLPendingSliceCopies.outside _ _ No)). exact Before.
Qed.
Lemma separate j a b :
  negb (existsb (Nat.eqb j) (List.app (AguaLBce.writes a) (AguaLBce.writes b))) = true ->
  unwritten j a = true /\ unwritten j b = true.
Proof.
  intro Neither. unfold unwritten. apply negb_true_iff in Neither.
  assert (Absent : forall xs, (forall x, In x xs ->
      In x (List.app (AguaLBce.writes a) (AguaLBce.writes b))) ->
      negb (existsb (Nat.eqb j) xs) = true).
  { intros xs Sub. destruct (existsb (Nat.eqb j) xs) eqn:Found;[|reflexivity].
    apply existsb_exists in Found as (x & Member & Hit).
    assert (Both : existsb (Nat.eqb j) (List.app (AguaLBce.writes a) (AguaLBce.writes b)) = true).
    { apply existsb_exists. exists x. split;[exact (Sub x Member)|exact Hit]. }
    rewrite Neither in Both. discriminate Both. }
  split; apply Absent; intros x Member;apply in_or_app;[left|right];exact Member.
Qed.
Fixpoint Scope k c s {struct c} : Prop :=
  match c with
  | Seq a b => Scope k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => exists j, Held j a s
  | St64T _ e _ _ => forall u, evalE e s = Ok u -> u = W 1
  | _ => True
  end.
Lemma guarded k j c s : Held j c s -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s [Uses [No Before]]; cbn [tagged] in Uses; cbn [Scope];try exact I.
  - apply andb_true_iff in Uses as [A B]. destruct (separate j a b No) as [NA NB].
    assert (First : Held j a s) by exact (conj A (conj NA Before)).
    split;[exact (IHa s First)|]. intros t Run.
    exact (IHb t (conj B (conj NB (keep _ _ _ _ _ First Run)))).
  - apply andb_true_iff in Uses as [A B]. destruct (separate j a b No) as [NA NB].
    exact (conj (IHa s (conj A (conj NA Before))) (IHb s (conj B (conj NB Before)))).
  - exists j. exact (conj Uses (conj No Before)).
  - destruct t;try discriminate Uses. apply Nat.eqb_eq in Uses. subst j.
    intros u Read. cbn [evalE] in Read. injection Read as Eq. subst u. exact Before.
Qed.
Lemma entry k c s : Header c -> tag s = W 1 -> Scope k c s.
Proof.
  intros (x & j & tail & -> & Uses & No) High.
  split;[exact I|]. intros t Read. rewrite (AguaLPendingSliceDirect.loaded _ _ _ _ Read).
  split;[exact I|]. intros mid SetTier. cbn [shift step evalE bind] in SetTier.
  injection SetTier as Eq. subst mid. apply (guarded _ j).
  split; [exact Uses|]. split; [exact No|].
  change (locals (setLoc (setLoc s x (poolTop (heap s))) j
    (poolTier (locals (setLoc s x (poolTop (heap s))) x))) j = W 1).
  cbn [locals setLoc]. rewrite !Nat.eqb_refl. exact High.
Qed.

Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Theorem reached owner k c s :
  At owner k c s -> selected owner = true -> Scope k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b;[exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - destruct (IH Pick) as [j Fixed]. exact (guarded _ _ _ _ Fixed).
  - destruct (IH Pick) as [j Fixed]. exists j.
    exact (conj (proj1 Fixed) (conj (proj1 (proj2 Fixed)) (keep _ _ _ _ _ Fixed Prefix))).
  - apply (entry _ _ _ (headers _ _ Pick Lookup)).
    exact (AguaLPendingTempListAfterHigh.high input pins _ _ _ _
      (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup) (scratch _ Pick)).
Qed.
Theorem tier owner k a e i value s u :
  At owner k (St64T a e i value) s -> selected owner = true ->
  evalE e s = Ok u -> u = W 1.
Proof. intros Path Pick Read. exact (reached _ _ _ _ Path Pick u Read). Qed.
End Actual.
End AguaLPendingTempListAfterTagged.
Print Assumptions AguaLPendingTempListAfterTagged.headers
  AguaLPendingTempListAfterTagged.reached
  AguaLPendingTempListAfterTagged.tier.
