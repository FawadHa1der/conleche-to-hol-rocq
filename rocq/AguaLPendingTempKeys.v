(** Classify every ordinary intern_succ site. The recursive interner
    checks its own result, the parameter constructor needs a valid
    physical store, and both infer arms require a visible sort row. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingPersistentCode AguaLPendingExprRows AguaLPendingParamOrigins
  AguaLPendingWorkerLevelRead AguaLPendingWorkerLevelSites AguaLPendingChildLevelSites
  AguaLPendingNameFrame AguaLProtectedArray AguaLPendingPinReadLevel AguaLPendingTempHandles AguaLPendingTempReads
  AguaLPendingTempLookup AguaLPendingTempRoute AguaLPendingTempSites
  AguaLPendingTempSuccessors AguaLPendingTempFlow AguaLPendingTempIntern
  AguaLPendingTempParamBounds AguaLPendingTempParamPath AguaLPendingTempSortPath
  AguaCheckerSourcePart023 AguaCheckerSourcePart030 AguaCheckerSourcePart048
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempKeys.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingPinReadLevel.
Module L := AguaLPendingWorkerLevelRead.
Module B := AguaLPendingTempParamBounds.
Module A := AguaLPendingTempParamPath.
Module T := AguaLPendingTempSortPath.
Module F := AguaLPendingTempFlow.
Module J := AguaLPendingTempSites.
Module V := AguaLPendingTempLookup.
Module H := AguaLPendingTempRoute.
Module C := AguaLPendingChildLevelSites.
Module ZS := AguaLPendingWorkerLevelSites.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_succ")
  | _ => true
  end.
Definition special owner :=
  (String.eqb owner "infer_body" || String.eqb owner "infer_body_io") ||
  (String.eqb owner "lv_intern" || String.eqb owner "str_param_sort").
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
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => f = "intern_succ" ->
      forall x, evalArgs es s = Ok [x] -> Low x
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

Lemma inference k s tail rest :
  T.LowRows (heap s) -> quiet tail = true -> quiet rest = true ->
  Scope k
    (Seq (Call [4%nat;5%nat;6%nat;7%nat] "e_view" [Var 3])
      (Seq (Ite (Compare Eq (Var 4) (Const (W 2)))
        (Seq (Call [8%nat] "intern_succ" [Var 5]) tail) Skip) rest)) s.
Proof.
  intros Rows Tail Rest.
  split;[apply trivial;reflexivity|]. intros mid Run.
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & u & Eval & Call & Last).
  change (Ok [locals s 3] = Ok xs) in Eval. injection Eval as Eq. subst xs mid.
  rewrite invoke_from_run in Call.
  destruct (run P k "e_view" [locals s 3] (heap s)) as [[reply t]|err] eqn:View;[|discriminate].
  injection Call as Values End. subst vs u.
  split;[|intros;apply trivial;exact Rest]. intros [|] Test;[|exact I].
  change (Ok (X64Words.eqb (hd (W 0) reply) (W 2)) = Ok true) in Test.
  injection Test as Tag. apply X64Words.eqb_spec in Tag.
  destruct (E.viewed _ _ _ _ _ Tag View) as (_ & d & i & Row).
  split;[|intros;apply trivial;exact Tail]. intros _ x Args.
  change (Ok [hd (W 0) (tl reply)] = Ok [x]) in Args.
  injection Args as Value. subst x. exact (Rows _ _ _ Row).
Qed.
Lemma parameter k s : B.Store (heap s) -> Scope k (body AguaCheckerSourceFn1550) s.
Proof.
  intro Store. cbn [body AguaCheckerSourceFn1550].
  split;[apply trivial;reflexivity|]. intros mid Run.
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & u & Eval & Call & Last).
  change (Ok [locals s 0] = Ok xs) in Eval. injection Eval as Eq. subst xs mid.
  split;[|intros;apply trivial;reflexivity]. intros _ x Args.
  change (Ok [hd (W 0) vs] = Ok [x]) in Args.
  injection Args as Value. subst x. exact (B.low _ _ _ _ _ Store Call).
Qed.
Lemma level k s : Scope k (body AguaCheckerSourceFn0982) s.
Proof.
  cbn [body AguaCheckerSourceFn0982].
  split;[apply trivial;reflexivity|]. intros a _.
  split;[apply trivial;reflexivity|]. intros b _.
  split;[apply trivial;reflexivity|]. intros c _.
  split;[apply trivial;reflexivity|]. intros mid Run.
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last). subst mid.
  split;[|intros;apply trivial;reflexivity]. intros [|] _;[|exact I].
  split;[|intros;apply trivial;reflexivity]. intros _ x Args.
  change (Ok [hd (W 0) vs] = Ok [x]) in Args.
  injection Args as Value. subst x. exact (AguaLPendingTempIntern.low _ _ _ _ _ Call).
Qed.
Definition At n c s := match n with O => True | Datatypes.S k => Scope k c s end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : ordinary root = true.
Hypothesis Initial : B.Store initial.
Hypothesis Rows : T.LowRows initial.
Hypothesis SortKeys : T.Keys root fuel actual initial.

Lemma enter f n fd s :
  AguaLPendingPersistentCode.active f = true ->
  lookup P f = Some fd -> site f n (body fd) s -> At n (body fd) s.
Proof.
  intros Active Find Path. destruct n as [|k];[exact I|].
  pose proof (closed _ checked _ _ Find Active) as Which.
  apply orb_true_iff in Which as [Special|Clear];[|exact (trivial _ _ _ Clear)].
  unfold special in Special. apply orb_true_iff in Special as [Pair|Cases].
  - destruct (T.path root fuel actual initial SortKeys _ _ _ _ Root Rows Path)
      as [[Below _]|[_ Sort]].
    { apply orb_true_iff in Pair as [Eq|Eq];apply String.eqb_eq in Eq;subst f;discriminate Below. }
    apply orb_true_iff in Pair as [Body|IO].
    + apply String.eqb_eq in Body. subst f. rewrite C.body_code in Find. injection Find as Eq. subst fd.
      cbn [At body AguaCheckerSourceFn0757 AguaCheckerSourceFn0758]. apply inference;[exact Sort|reflexivity|reflexivity].
    + apply String.eqb_eq in IO. subst f. rewrite C.io_code in Find. injection Find as Eq. subst fd.
      cbn [At body AguaCheckerSourceFn0757 AguaCheckerSourceFn0758]. apply inference;[exact Sort|reflexivity|reflexivity].
  - apply orb_true_iff in Cases as [Rec|Str].
    + apply String.eqb_eq in Rec. subst f. rewrite L.code in Find. injection Find as Eq. subst fd.
      exact (level k s).
    + apply String.eqb_eq in Str. subst f. rewrite ZS.str_code in Find. injection Find as Eq. subst fd.
      destruct (A.path root fuel actual initial _ _ _ _ Root Initial Path) as [[Below _]|[_ Store]].
      * discriminate Below.
      * exact (parameter k s Store).
Qed.
Lemma path owner n c s : site owner n c s -> At n c s.
Proof.
  assert (Active : AguaLPendingPersistentCode.active root = true).
  { pose proof Root as Both. unfold ordinary in Both. apply andb_true_iff in Both. exact (proj1 Both). }
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Active Lookup (@Begin _ _ _ _ _ Lookup)).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - specialize (IH value Guard). destruct value;exact IH.
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - pose proof (AguaLPendingNameFrame.prefix
      (AguaLProtectedArray.arraySafeb 136 AguaLPendingPersistentCode.active)
      (fun _:mem => True) (AguaLPendingNameFrame.array_closed 136 (or_introl eq_refl))
      (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
      _ _ _ _ _ _ _ _ Active Path) as Enabled.
    exact (enter _ _ _ _ (proj1 Enabled) Lookup (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)).
Qed.
Theorem keys : F.Keys root fuel actual initial.
Proof.
  intros owner k xs args s key Path Eval.
  exact (path _ _ _ _ Path eq_refl key Eval).
Qed.
End Root.

Definition Substitutions root fuel actual initial :=
  forall k s, Reach root fuel actual initial "lv_sub_int" (Datatypes.S k) J.subcall s ->
    Low (locals s 0) /\ V.Span (heap s) (locals s 3) (locals s 4).
Theorem raw root fuel actual initial graph :
  ordinary root = true -> root <> "lv_intern" ->
  Observed graph initial -> E.Sorts initial ->
  T.Keys root fuel actual initial ->
  Substitutions root fuel actual initial -> J.LookupInputs root fuel actual initial ->
  AguaLPendingParamOrigins.Raw root fuel actual initial.
Proof.
  intros Root Outside Seen Sorts Inserts Subs Lookups.
  pose proof (AguaLPendingTempSuccessors.observed _ _ Seen) as Start.
  pose proof (keys _ _ _ _ Root (A.initial_store _ _ Seen) (T.table _ _ Seen Sorts) Inserts) as Keys.
  refine (J.raw _ _ _ _ _ Lookups Outside (F.width _ _ _ _ Keys Root Start)).
  intros k s Path. destruct (Subs _ _ Path) as [Base Span].
  exact (conj Base (conj (F.sub _ _ _ _ Keys Root Start _ _ Path) Span)).
Qed.
End AguaLPendingTempKeys.
Print Assumptions AguaLPendingTempKeys.raw.
