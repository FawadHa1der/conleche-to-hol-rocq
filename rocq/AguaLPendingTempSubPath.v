(** The level passed to lv_sub_int is either a visible sort field
    read by lp_go or the head of a nonempty active level slice.
    Neither the substitution result nor an O.Raw premise is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBceState AguaLArenaMemoFindFunction AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingExprRows AguaLPendingMemoSortHits AguaLPendingPinReadLevel
  AguaLPendingParamVectors AguaLPendingTempHandles AguaLPendingTempLookup
  AguaLPendingTempRoute AguaLPendingTempSites AguaLPendingTempKeys
  AguaLPendingTempSortPath AguaCheckerSourcePart029 AguaCheckerSourcePart031
  AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBceState AguaLArenaMemoFindFunction AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSubPath.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module E := AguaLPendingExprRows.
Module M := AguaLPendingMemoSortHits.
Module V := AguaLPendingTempLookup.
Module S := AguaLPendingTempSites.
Module H := AguaLPendingTempRoute.
Module T := AguaLPendingTempSortPath.
Module G := AguaLPendingWorkerGraphCode.

Definition special o :=
  (String.eqb o "lv_sub_int" || String.eqb o "sl_memo") ||
  (String.eqb o "sle_go" || String.eqb o "sls_go") || String.eqb o "lp_go".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "lv_sub_int" || String.eqb f "sl_memo")
  | _ => true
  end.
Definition policy (p:program) := forallb
  (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> quiet (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At Other;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd.
    rewrite Other in Head. exact Head.
  - exact (IH Tail _ _ At Other).
Qed.
Lemma lp_code : lookup P "lp_go" = Some AguaCheckerSourceFn0941.
Proof. reflexivity. Qed.
Lemma sle_code : lookup P "sle_go" = Some AguaCheckerSourceFn1520.
Proof. reflexivity. Qed.
Lemma sls_code : lookup P "sls_go" = Some AguaCheckerSourceFn1524.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add exec invoke X64Words.eqb.
Definition Env m base count := forall j n, 0 <= j < U count ->
  ld64 m (tier0 136) (add base (W j)) = Ok n -> Low n.
Lemma head m base count n :
  Env m base count -> count <> W 0 -> ld64 m (tier0 136) base = Ok n -> Low n.
Proof.
  intros Vector Nonzero Load. apply (Vector 0 n);[|now rewrite add_zero].
  pose proof (U_range count). assert (U count <> 0).
  { intro Eq. apply Nonzero. apply U_injective. now rewrite AguaLPendingParamVectors.zero. } lia.
Qed.
Definition Vector s := V.Span (heap s) (locals s 5) (locals s 6).
Definition Replacement s := V.Span (heap s) (locals s 3) (locals s 4).
Definition Sub s := Low (locals s 0) /\ Replacement s.
Definition Input f s :=
  (f = "sl_memo" -> Low (locals s 0)) /\ (f = "lv_sub_int" -> Sub s).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es =>
      (forall vs, evalArgs es s = Ok vs -> Input f (State (heap s) (localsInit vs))) /\
      (owner = "lv_sub_int" -> f = "lp_substl" -> Sub s)
  | _ => True
  end.
Lemma plain owner k c s : owner <> "lv_sub_int" -> quiet c = true -> Scope owner k c s.
Proof.
  intro Other. revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - intros j u. exact (IHa _ _ Safe).
  - split;[|intro Eq;contradiction].
    intros vs _;split;intro Eq;subst f;discriminate.
Qed.
Lemma reset k s : Sub s -> Scope "lv_sub_int" k (body AguaCheckerSourceFn0992) s.
Proof.
  intros [Base Span]. cbn [body AguaCheckerSourceFn0992].
  split;[exact I|]. intros u Store. cbn [step evalE bind] in Store.
  destruct (bound (W 192) (words (heap s) (tier0 1)));[|discriminate].
  injection Store as Same. subst u. split.
  - split;[intros;split;discriminate|]. intros _ _. split;[exact Base|].
    intros j n Inside Load. apply (Span j n Inside). unfold V.cell,ld64 in Load |- *. exact Load.
  - intros t _. split;[|intros;exact I].
    split;[intros;split;discriminate|intros _;discriminate].
Qed.
Lemma memo k s : Sub s -> Scope "sl_memo" k (body AguaCheckerSourceFn1515) s.
Proof.
  intro Input0. cbn [body AguaCheckerSourceFn1515].
  split;[apply plain;[discriminate|reflexivity]|]. intros mid First.
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & u & Eval & Call & Last).
  change (Ok [locals s 0;W 0] = Ok xs) in Eval. injection Eval as Eq. subst xs.
  destruct (memo_find_invoke P "ilpl_find" M.schema k s _ _ vs u M.find_code Call)
    as (_ & Same & _). subst u mid.
  split;[exact (conj I I)|]. intros t Guard.
  destruct (H.skipped _ _ _ _ _ Guard eq_refl) as [_ Back]. subst t.
  split;[|intros;apply plain;[discriminate|reflexivity]].
  split;[|discriminate]. intros args Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args.
  split;[discriminate|intros _;exact Input0].
Qed.
Lemma environment k s :
  (locals s 1 <> W 0 -> Env (heap s) (locals s 0) (locals s 1) /\ Vector s) ->
  Scope "sle_go" k (body AguaCheckerSourceFn1520) s.
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1520].
  split;[exact (conj I I)|]. intros t Guard.
  destruct (H.skipped _ _ _ _ _ Guard eq_refl) as [Test Back]. subst t.
  change (Ok (X64Words.eqb (locals s 1) (W 0)) = Ok false) in Test.
  injection Test as N. pose proof (proj1 (X64Words.eqb_false _ _) N) as Nonempty.
  destruct (Before Nonempty) as [Span Keep].
  split;[|intros;apply plain;[discriminate|reflexivity]].
  split;[|discriminate]. intros args Args. cbn [evalArgs evalE bind] in Args.
  destruct (ld64 (heap s) (tier0 136) (locals s 0)) as [x|err] eqn:Read;
    cbn [bind] in Args;[|discriminate].
  injection Args as Eq. subst args. split;[discriminate|intros _].
  exact (conj (head _ _ _ _ Span Nonempty Read) Keep).
Qed.
Lemma levels k s :
  (locals s 1 <> W 0 -> V.Span (heap s) (locals s 0) (locals s 1) /\ Vector s) ->
  Scope "sls_go" k (body AguaCheckerSourceFn1524) s.
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1524].
  split;[exact (conj I I)|]. intros t Guard.
  destruct (H.skipped _ _ _ _ _ Guard eq_refl) as [Test Back]. subst t.
  change (Ok (X64Words.eqb (locals s 1) (W 0)) = Ok false) in Test.
  injection Test as N. pose proof (proj1 (X64Words.eqb_false _ _) N) as Nonempty.
  destruct (Before Nonempty) as [Span Keep].
  split;[|intros;apply plain;[discriminate|reflexivity]].
  split;[|discriminate]. intros args Args. cbn [evalArgs evalE bind] in Args.
  destruct (ld64 (heap s) (tierA 0 (evalBin BShr (locals s 0) (W 40)))
    (evalBin BAnd (locals s 0) (W 1099511627775))) as [x|err] eqn:Read;
    cbn [bind] in Args;[|discriminate].
  injection Args as Eq. subst args. split;[discriminate|intros _].
  exact (conj (V.head _ _ _ _ Span Nonempty Read) Keep).
Qed.
Lemma sort k s :
  (forall t mid, step P (exec P k)
    (Ite (Compare Eq (Var 5) (Const (W 0))) (Stop (Const (W 0))) Skip) s = Ok (Normal,t) ->
    step P (exec P k) (Call [9%nat;10%nat;11%nat] "der_b" [Var 0])
      t = Ok (Normal,mid) -> T.LowRows (heap mid)) ->
  Scope "lp_go" k (body AguaCheckerSourceFn0941) s.
Proof.
  intro Rows. cbn [body AguaCheckerSourceFn0941].
  split;[exact (conj I I)|]. intros start Guard.
  split;[apply plain;[discriminate|reflexivity]|]. intros mid Run.
  specialize (Rows start mid Guard Run).
  split;[exact (conj I I)|]. intros t Keep.
  destruct (H.skipped _ _ _ _ _ Keep eq_refl) as [_ Back]. subst t.
  split;[exact I|]. intros a Tag. cbn [step] in Tag.
  destruct (bind_ok Tag) as [tag [_ Done]]. injection Done as Eq. subst a.
  split;[exact I|]. intros b Tier. cbn [step evalE bind] in Tier.
  injection Tier as Eq. subst b.
  split;[exact I|]. intros c Index. cbn [step evalE bind] in Index.
  injection Index as Eq. subst c.
  split;[exact (conj I I)|]. intros t Flag.
  destruct (H.skipped _ _ _ _ _ Flag eq_refl) as [Open Back]. subst t.
  split;[apply plain;[discriminate|reflexivity]|]. intros t Zero.
  destruct (H.skipped _ _ _ _ _ Zero eq_refl) as [_ Back]. subst t.
  split;[apply plain;[discriminate|reflexivity]|]. intros t Lit.
  destruct (H.skipped _ _ _ _ _ Lit eq_refl) as [_ Back]. subst t.
  split;[|intros;apply plain;[discriminate|reflexivity]]. split;[|exact I].
  split;[exact (conj I I)|]. intros t Bound.
  destruct (H.skipped _ _ _ _ _ Bound eq_refl) as [Count Back]. subst t.
  split;[exact I|]. intros t Assign9. cbn [step] in Assign9.
  destruct (bind_ok Assign9) as [x [Read End]]. injection End as Eq. subst t.
  split;[|intros;apply plain;[discriminate|reflexivity]].
  split;[|discriminate]. intros args Args. cbn [evalArgs evalE bind] in Args.
  injection Args as Eq. subst args. split;[intros _|discriminate].
  exact (Rows _ _ _ (E.row (heap mid) (locals mid 0) (E.Index (locals mid 0)) x
    Open Count Read)).
Qed.
Definition At owner n c s := match n with
  | O => True | Datatypes.S k => Scope owner k c s
  end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Definition ReadSites :=
  (forall k s, site "sl_memo" (Datatypes.S k) (body AguaCheckerSourceFn1515) s ->
    Replacement s) /\
  (forall k s, site "sle_go" (Datatypes.S k) (body AguaCheckerSourceFn1520) s ->
    locals s 1 <> W 0 -> Env (heap s) (locals s 0) (locals s 1) /\ Vector s) /\
  (forall k s, site "sls_go" (Datatypes.S k) (body AguaCheckerSourceFn1524) s ->
    locals s 1 <> W 0 -> V.Span (heap s) (locals s 0) (locals s 1) /\ Vector s).
Hypothesis Active : G.ordinary root = true.
Hypothesis Initial : T.LowRows initial.
Hypothesis Inserts : T.Keys root fuel actual initial.
Hypothesis Start : root <> "sl_memo" /\ root <> "lv_sub_int".
Hypothesis Reads : ReadSites.
Lemma enter f n fd s :
  lookup P f = Some fd -> site f n (body fd) s -> Input f s -> At f n (body fd) s.
Proof.
  intros Find Path Arg. destruct n as [|k];[exact I|].
  destruct (special f) eqn:Check.
  2:{ apply plain;[intro Eq;subst f;discriminate Check|exact (closed _ checked _ _ Find Check)]. }
  unfold special in Check. apply orb_true_iff in Check as [Other|Expr].
  - apply orb_true_iff in Other as [Pair|Slices].
    + apply orb_true_iff in Pair as [Sub0|Memo].
      * apply String.eqb_eq in Sub0. subst f. rewrite S.sub_code in Find. injection Find as Eq.
        subst fd. exact (reset _ _ (proj2 Arg eq_refl)).
      * apply String.eqb_eq in Memo. subst f. rewrite M.code in Find. injection Find as Eq.
        subst fd. exact (memo _ _ (conj (proj1 Arg eq_refl) (proj1 Reads _ _ Path))).
    + apply orb_true_iff in Slices as [Env0|List0].
      * apply String.eqb_eq in Env0. subst f. rewrite sle_code in Find. injection Find as Eq.
        subst fd. exact (environment _ _ (proj1 (proj2 Reads) _ _ Path)).
      * apply String.eqb_eq in List0. subst f. rewrite sls_code in Find. injection Find as Eq.
        subst fd. exact (levels _ _ (proj2 (proj2 Reads) _ _ Path)).
  - apply String.eqb_eq in Expr. subst f. rewrite lp_code in Find. injection Find as Eq.
    subst fd. apply sort. intros t mid Guard Run. cbn [body AguaCheckerSourceFn0941] in Path.
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Path Guard) as Next.
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Next Run) as Later.
    destruct (T.path root fuel actual initial Inserts _ _ _ _ Active Initial Later)
      as [[Below _]|[_ Rows]];[discriminate Below|exact Rows].
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - refine (enter _ _ _ _ Lookup (@Begin _ _ _ _ _ Lookup) _).
    destruct Start as [A B]. split;intro Eq;contradiction.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - refine (enter _ _ _ _ Lookup (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) _).
    exact (proj1 IH _ Args).
Qed.
Theorem substitutions : AguaLPendingTempKeys.Substitutions root fuel actual initial.
Proof.
  intros k s Path. exact (proj2 (path _ _ _ _ Path) eq_refl eq_refl).
Qed.
End Root.
End AguaLPendingTempSubPath.
Print Assumptions AguaLPendingTempSubPath.substitutions.
