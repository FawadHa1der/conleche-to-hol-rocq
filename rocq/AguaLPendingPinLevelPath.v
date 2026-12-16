(** A path invariant for actual pin calls. Readers enter with a valid
    level graph. Successful prefixes preserve such a graph. Calls outside
    the readers are checked separately for absence of level descendants. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingPinTrees
  AguaLPendingPinWatch AguaLPendingPinReadLevel
  AguaCheckerSourceProgram AguaLPendingPinAnon AguaCheckerSourcePart045.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingPinTrees
  AguaLPendingPinWatch AguaLPendingPinReadLevel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinLevelPath.
Local Notation P := AguaCheckerSourceProgram.

Definition passive f := quiet f || existsb (String.eqb f)
  ["rom_put";"intern_zero";"zero_push";"intern_param";"param_push"].
Definition pushed f := existsb (String.eqb f) ["succ_push";"max_push";"imax_push"].
Definition pairName f := f = "intern_max" \/ f = "intern_imax".
Definition pairPush f := f = "max_push" \/ f = "imax_push".

Inductive Guard : string -> mem -> list word -> Prop :=
| Other : forall f m xs, passive f = true -> Guard f m xs
| Reader : forall f m xs, reader f = true -> Live m -> Guard f m xs
| Level : forall m xs, Live m -> Guard "rom_level" m xs
| Succ : forall m a, Value m a -> Guard "intern_succ" m [a]
| Both : forall f m a b, pairName f -> Pair m a b -> Guard f m [a;b]
| Unary : forall m xs, (forall a j, xs = [W 0;a;j] -> Value m a) -> Guard "succ_push" m xs
| BinaryPush : forall f m xs, pairPush f ->
    (forall a b j, xs = [W 0;a;b;j] -> Pair m a b) -> Guard f m xs.

Fixpoint silent c := match c with
  | Seq a b | Ite _ a b => silent a && silent b
  | While _ a => silent a
  | Call _ f _ => passive f
  | _ => true
  end.
Fixpoint flat c := match c with
  | Seq a b | Ite _ a b => flat a && flat b
  | While _ _ => false
  | _ => true
  end.
Definition boundary (p:program) := forallb (fun e =>
  (negb (passive (fst e) || pushed (fst e)) || silent (body (snd e))) &&
  (negb (reader (fst e)) || flat (body (snd e)))) p.

Lemma classified : boundary P = true.
Proof. vm_compute. reflexivity. Qed.

Lemma classify p : boundary p = true -> forall owner fd,
  lookup p owner = Some fd ->
  ((passive owner || pushed owner) = true -> silent (body fd) = true) /\
  (reader owner = true -> flat (body fd) = true).
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [boundary forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as SameDecl. subst fd.
    apply andb_true_iff in Head as [A B]. split.
    + intros Yes. rewrite Yes in A. exact A.
    + intros Yes. rewrite Yes in B. exact B.
  - exact (IH Tail owner fd Lookup).
Qed.

Local Opaque AguaCheckerSourceProgram invoke exec U W.
Fixpoint Scope (k:nat) c (s:state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => silent a = true
  | Call _ f args => forall xs, evalArgs args s = Ok xs -> Guard f (heap s) xs
  | _ => True
  end.

Lemma trivial_scope k c s : silent c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Safe; cbn [silent] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ A)|intros mid _;exact (IHb _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A) (IHb _ B)).
  - exact Safe.
  - intros values _. exact (Other _ _ _ Safe).
Qed.

Lemma live_scope k c s : flat c = true -> checkStmt true c = true ->
  Live (heap s) -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Shape Safe Now; cbn [flat] in Shape; cbn [checkStmt] in Safe;
    cbn [Scope]; try exact I; try discriminate Shape.
  - apply andb_true_iff in Shape as [A B]. apply andb_true_iff in Safe as [C D].
    split; [exact (IHa _ A C Now)|].
    intros mid Prefix. exact (IHb _ B D (preserve _ _ _ _ _ C Prefix Now)).
  - apply andb_true_iff in Shape as [A B]. apply andb_true_iff in Safe as [C D].
    exact (conj (IHa _ A C Now) (IHb _ B D Now)).
  - intros values _. apply orb_true_iff in Safe as [Free|Special].
    + apply orb_true_iff in Free as [Quiet|Read].
      * apply Other. unfold passive. rewrite Quiet. reflexivity.
      * exact (Reader _ _ _ Read Now).
    + apply orb_true_iff in Special as [Put|Read].
      * apply andb_true_iff in Put as [Name _]. apply String.eqb_eq in Name. subst f.
        apply Other. reflexivity.
      * apply andb_true_iff in Read as [_ Name]. apply String.eqb_eq in Name. subst f.
        exact (Level _ _ Now).
Qed.

Lemma skip_branch k test a s t :
  (forall u, step P (exec P k) a s <> Ok (Normal,u)) ->
  step P (exec P k) (Ite test a Skip) s = Ok (Normal,t) -> s = t.
Proof.
  intros No Run. cbn [step] in Run. destruct (bind_ok Run) as [b [_ Taken]].
  destruct b; [exact (False_rect _ (No t Taken))|]. injection Taken as SameState. exact SameState.
Qed.

Lemma no_return k es s t : step P (exec P k) (Return es) s <> Ok (Normal,t).
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [vs [_ Done]]. discriminate Done.
Qed.

Fixpoint ending c := match c with
  | Return _ | Stop _ => true
  | Seq _ tail => ending tail
  | _ => false
  end.

Lemma bypass k test a s t :
  step P (exec P k) (Ite test a Skip) s = Ok (Normal,t) -> ending a = true -> s = t.
Proof.
  intros Run Ended. refine (skip_branch k test a s t _ Run).
  clear Run. revert s Ended.
  induction a as
    [|x e|a j e|a j e|a IHa b IHb|test' a IHa b IHb|test' a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros s E u Step; cbn [ending] in E; try discriminate E.
  - destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ Step) as [mid Rest].
    exact (IHb _ E _ Rest).
  - exact (no_return _ _ _ _ Step).
  - cbn [step] in Step. destruct (bind_ok Step) as [v [_ Done]]. discriminate Done.
Qed.

Lemma rom k s : Live (heap s) -> Scope k (body AguaCheckerSourceFn1451) s.
Proof.
  intros Good. cbn [body AguaCheckerSourceFn1451].
  split; [exact I|]. intros start Load.
  pose proof (preserve k (Assign 1 (Ld8 244 (Var 0))) s Normal start eq_refl Load Good) as Begun.
  split; [apply trivial_scope;reflexivity|].
  intros next Zero. pose proof (bypass _ _ _ _ _ Zero eq_refl) as Back. subst next.
  split; [apply trivial_scope;reflexivity|].
  intros next Param. pose proof (bypass _ _ _ _ _ Param eq_refl) as Back. subst next.
  split; [intros xs _;exact (Level _ _ Begun)|].
  intros x GetA. destruct Begun as [g ReadyG].
  destruct (first _ _ _ _ _ (read k) ReadyG GetA) as (ga & ReadyA & _ & A).
  split.
  { split; [|exact I]. split; [|intros;apply trivial_scope;reflexivity].
    intros xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    apply Succ. exists ga. exact (conj ReadyA A). }
  intros next SuccCase. pose proof (bypass _ _ _ _ _ SuccCase eq_refl) as Back. subst next.
  split; [intros xs _;apply Level;exists ga;exact ReadyA|].
  intros y GetB.
  destruct (second _ _ _ _ _ (read k) ReadyA A GetB) as (gb & ReadyB & _ & A' & B).
  split.
  { split; [|exact I]. split; [|intros;apply trivial_scope;reflexivity].
    intros xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    apply Both; [left;reflexivity|]. exists gb. exact (conj ReadyB (conj A' B)). }
  intros next MaxCase. pose proof (bypass _ _ _ _ _ MaxCase eq_refl) as Back. subst next.
  split; [apply trivial_scope;reflexivity|].
  intros next StopCase. pose proof (bypass _ _ _ _ _ StopCase eq_refl) as Back. subst next.
  split; [|intros;apply trivial_scope;reflexivity].
  intros xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
  apply Both; [right;reflexivity|]. exists gb. exact (conj ReadyB (conj A' B)).
Qed.

Definition Bodies := forall f fd k m xs,
  Guard f m xs -> lookup P f = Some fd -> Scope k (body fd) (State m (localsInit xs)).
Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scope k c s end.

Theorem restrict fuel initial owner n c s :
  Bodies -> Live initial -> site fuel initial owner n c s -> AtFuel n c s.
Proof.
  intros Support Start Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH GuardStep|owner k test a s Path IH GuardStep
    |owner k test a s mid Path IH GuardStep Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    exact (Support "intern_all_pins" fd k initial []
      (Reader "intern_all_pins" _ _ eq_refl Start) Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (trivial_scope k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (Support f fd j (heap s) values (IH values Args) Lookup).
Qed.

End AguaLPendingPinLevelPath.
Print Assumptions AguaLPendingPinLevelPath.classified
  AguaLPendingPinLevelPath.rom AguaLPendingPinLevelPath.restrict.
