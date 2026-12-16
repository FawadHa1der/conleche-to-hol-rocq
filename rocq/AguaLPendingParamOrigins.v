(** A reached interner argument in lv_intern comes from the tag-four
    lv_node branch. This classification does not rely on key or level
    denotation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingPinReadLevel AguaLPendingWorkerLevelRead AguaLPendingLqPath
  AguaLProtectedArray AguaLPendingKeyScope AguaLPendingKeyValues AguaLPendingPersistentCode AguaLPendingPinLevelPath AguaLPendingNameFrame
  AguaLPendingMissScope AguaLPendingExprRows AguaLPendingParamRows AguaLPendingParamRead
  AguaCheckerSourcePart030 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamOrigins.
Local Notation P := AguaCheckerSourceProgram.
Module R := AguaLPendingParamRows.
Module L := AguaLPendingWorkerLevelRead.
Module T := AguaLPendingParamRead.
Module N := AguaLPendingNameFrame.
Module K := AguaLPendingKeyScope.

Definition node := Call [1%nat;2%nat;3%nat] "lv_node" [Var 0].
Definition Raw root fuel actual initial :=
  forall k s x, Reach root fuel actual initial "lv_intern" (Datatypes.S k) node s ->
    T.Temp (heap s) (locals s 0) x -> AguaLPendingKeyValues.Named (heap s) x.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_param")
  | _ => true
  end.
Definition special owner :=
  String.eqb owner "lv_intern" || String.eqb owner "str_param_sort" || String.eqb owner "slp_go".
Definition policy (p:program) :=
  forallb (fun e => negb (AguaLPendingPersistentCode.active (fst e)) ||
    special (fst e) || quiet (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall f fd, lookup p f = Some fd ->
  AguaLPendingPersistentCode.active f = true -> special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [policy forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    intro Yes. rewrite Yes in Head. exact Head.
  - exact (IH Tail owner fd Lookup).
Qed.

Local Opaque AguaCheckerSourceProgram W U exec invoke X64Words.eqb.
Definition Source m x := (exists u i, R.Row m u i x) \/ AguaLPendingKeyValues.Named m x.
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => f = "intern_param" ->
      forall x, evalArgs es s = Ok [x] -> Source (heap s) x
  | _ => True
  end.
Lemma trivial k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. intros [|] _;[exact (IHa k s A)|exact (IHb k s B)].
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq. subst f. discriminate.
Qed.

Lemma level k s :
  (forall x, T.Temp (heap s) (locals s 0) x -> AguaLPendingKeyValues.Named (heap s) x) ->
  Scope k (body AguaCheckerSourceFn0982) s.
Proof.
  intro Temp. cbn [body AguaCheckerSourceFn0982].
  split;[apply trivial;reflexivity|]. intros mid First.
  pose proof (L.node _ _ _ _ _ First) as Same.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First) as (xs & vs & u & Eval & Call & Last).
  change (Ok [locals s 0] = Ok xs) in Eval. injection Eval as Values. subst xs.
  split;[apply trivial;reflexivity|]. intros next Zero.
  pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Zero eq_refl) as Back. subst next.
  split;[|intros;apply trivial;reflexivity]. intros [|] Tag;[|exact I].
  subst mid. change (Ok (X64Words.eqb (hd (W 0) vs) (W 4)) = Ok true) in Tag.
  injection Tag as Yes. apply X64Words.eqb_spec in Yes.
  split;[|intros;apply trivial;reflexivity].
  intros _ x Args. change (Ok [hd (W 0) (tl vs)] = Ok [x]) in Args.
  injection Args as X. subst x. rewrite Same.
  destruct (T.source _ _ _ _ _ Call Yes) as [Row|RawCell];
    [left;exact Row|right;exact (Temp _ RawCell)].
Qed.

Definition At owner n c s := owner = "str_param_sort" \/ owner = "slp_go" \/
  match n with O => True | Datatypes.S k => Scope k c s end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Active : AguaLPendingPersistentCode.active root = true.
Hypothesis Values : Raw root fuel actual initial.

Lemma enter f n fd s :
  AguaLPendingPersistentCode.active f = true -> lookup P f = Some fd ->
  site f n (body fd) s -> At f n (body fd) s.
Proof.
  intros Allowed Find Path.
  destruct n as [|k];[right;right;exact I|].
  pose proof (closed _ checked _ _ Find Allowed) as Which.
  apply orb_true_iff in Which as [Special|Clear];[|right;right;exact (trivial _ _ _ Clear)].
  unfold special in Special. apply orb_true_iff in Special as [Pair|Slp].
  - apply orb_true_iff in Pair as [Level|StringP].
    + apply String.eqb_eq in Level. subst f. rewrite L.code in Find. injection Find as Eq. subst fd.
      right. right. apply level. intros x Temp.
      exact (Values k s x (@First _ _ _ _ _ _ _ _ _ Path) Temp).
    + left. now apply String.eqb_eq.
  - right. left. now apply String.eqb_eq.
Qed.

Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Active Lookup (@Begin _ _ _ _ _ Lookup)).
  - destruct IH as [A|[B|Inner]];[now left|right;now left|right;right].
    exact (proj1 Inner).
  - destruct IH as [A|[B|Inner]];[now left|right;now left|right;right].
    exact (proj2 Inner mid Prefix).
  - destruct IH as [A|[B|Inner]];[now left|right;now left|right;right].
    specialize (Inner value Guard). destruct value;exact Inner.
  - destruct IH as [A|[B|Inner]];[now left|right;now left|right;right].
    exact (Inner k s).
  - destruct IH as [A|[B|Inner]];[now left|right;now left|right;right].
    destruct k as [|k];[exact I|exact Inner].
  - pose proof (N.prefix (AguaLProtectedArray.arraySafeb 136 AguaLPendingPersistentCode.active)
      (fun _:mem => True) (N.array_closed 136 (or_introl eq_refl))
      (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
      _ _ _ _ _ _ _ _ Active Path) as Enabled.
    exact (enter _ _ _ _ (proj1 Enabled) Lookup
      (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)).
Qed.

Definition Sources := forall owner k xs es s x,
  site owner (Datatypes.S k) (Call xs "intern_param" es) s ->
  evalArgs es s = Ok [x] -> Source (heap s) x.
Theorem sources :
  K.Params root fuel actual initial "str_param_sort" ->
  K.Params root fuel actual initial "slp_go" -> Sources.
Proof.
  intros StringP Slp owner k xs es s x Path Args.
  destruct (path _ _ _ _ Path) as [A|[B|Inner]].
  - subst owner. right. exact (StringP _ _ _ _ _ Path Args).
  - subst owner. right. exact (Slp _ _ _ _ _ Path Args).
  - exact (Inner eq_refl _ Args).
Qed.
End Root.
End AguaLPendingParamOrigins.
Print Assumptions AguaLPendingParamOrigins.sources.
