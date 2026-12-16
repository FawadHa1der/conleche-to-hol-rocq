(** Follow str_sup_3/4/5 through env_find and the respective List shape
    test. Only a live lookup and a singleton parameter vector can reach
    the intern_param call. No premise mentions the output of an interner. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLArenaNameMemorySyntax AguaLPendingPersistentCode AguaLPendingLqPath
  AguaLPendingNameFrame AguaLPendingNameFields AguaCheckerSourceProgram
  AguaCheckerSourcePart028 AguaCheckerSourcePart048.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLArenaNameMemorySyntax AguaLPendingPersistentCode AguaLPendingLqPath
  AguaLPendingNameFrame AguaLPendingNameFields.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingExprNames.
Local Notation P := AguaCheckerSourceProgram.
Definition Names root fuel args initial :=
  forall k s outputs es n,
    Reach root fuel args initial "str_param_sort" (Datatypes.S k) (Call outputs "intern_param" es) s ->
    evalArgs es s = Ok [n] ->
    exists nf name, denoteMemorySyntaxName (heap s) nf n = Some name.
Definition Tables m := forall n, RowParameter m n -> Readable m n.
Lemma tables_preserved k f args m vs t :
  active f = true -> run P k f args m = Ok (vs,t) -> Tables m -> Tables t.
Proof.
  intros Good Run Before n Param. pose proof (call _ _ _ _ _ _ Good Run) as Keep.
  exact (readable _ _ _ Keep (Before n (parameter_transfer _ _ _ Keep Param))).
Qed.
Definition list_site f := existsb (String.eqb f) ["list_ty_ok";"list_nil_ty_ok";"list_cons_ty_ok"].
Definition ordinary f := negb (list_site f || String.eqb f "str_param_sort").
Definition use o f := String.eqb o "str_param_sort" && String.eqb f "intern_param".
Definition input m f vs :=
  (list_site f = true -> localsInit vs 0 <> W 0 -> Row m (localsInit vs 1)) /\
  (f = "str_param_sort" -> RowParameter m (localsInit vs 0)).
Definition target m o f vs :=
  input m f vs /\ (use o f = true -> RowParameter m (hd (W 0) vs)).
Fixpoint usual o c := match c with
  | Seq a b | Ite _ a b => usual o a && usual o b
  | While _ a => usual o a
  | Call _ f _ => ordinary f && negb (use o f)
  | _ => true
  end.
Fixpoint Scope m o (k:nat) (c:stmt) s {struct c} : Prop := match c with
  | Seq a b => Scope m o k a s /\ forall mid, Frame m (heap s) ->
      step P (exec P k) a s = Ok (Normal,mid) -> Scope m o k b mid
  | Ite _ a b => Scope m o k a s /\ Scope m o k b s
  | While _ a => forall j u, Scope m o j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs -> Frame m (heap s) -> target m o f vs
  | _ => True
  end.
Definition special o := existsb (String.eqb o)
  ["str_sup_3";"str_sup_4";"str_sup_5";"list_ty_ok";"list_nil_ty_ok";"list_cons_ty_ok";"str_param_sort"].
Definition policy (p:program) := forallb
  (fun e => special (fst e) || usual (fst e) (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> usual o (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At Other; [discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd.
    rewrite Other in Head. exact Head.
  - exact (IH Tail _ _ At Other).
Qed.
Lemma default_input m f vs : ordinary f = true -> input m f vs.
Proof.
  unfold ordinary. intro Good. apply negb_true_iff in Good.
  apply orb_false_iff in Good as [Other Different]. split.
  - intro H. congruence.
  - intro H. subst f. discriminate Different.
Qed.
Lemma plain m o k c s : usual o c = true -> Scope m o k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Safe; cbn [usual] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ _ A)|intros mid _ _; exact (IHb _ _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intros vs _ _. apply andb_true_iff in Safe as [Good No].
    apply negb_true_iff in No. split;[apply default_input;exact Good|intro H;congruence].
Qed.
Lemma third : lookup P "str_sup_3" = Some AguaCheckerSourceFn1554.
Proof. reflexivity. Qed.
Lemma fourth : lookup P "str_sup_4" = Some AguaCheckerSourceFn1555.
Proof. reflexivity. Qed.
Lemma fifth : lookup P "str_sup_5" = Some AguaCheckerSourceFn1556.
Proof. reflexivity. Qed.
Lemma list_code : lookup P "list_ty_ok" = Some AguaCheckerSourceFn0925.
Proof. reflexivity. Qed.
Lemma nil_code : lookup P "list_nil_ty_ok" = Some AguaCheckerSourceFn0924.
Proof. reflexivity. Qed.
Lemma cons_code : lookup P "list_cons_ty_ok" = Some AguaCheckerSourceFn0923.
Proof. reflexivity. Qed.
Lemma sort_code : lookup P "str_param_sort" = Some AguaCheckerSourceFn1550.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke ld64 X64Words.eqb.
Lemma skip_call m o k xs f es b s :
  usual o (Call xs f es) = true ->
  (forall t vs, Scope m o k b (setLocs (State t (locals s)) xs vs)) ->
  Scope m o k (Seq (Call xs f es) b) s.
Proof.
  intros Quiet Next. split;[apply plain;exact Quiet|]. intros mid _ Run.
  cbn [step] in Run. destruct (bind_ok Run) as [values [_ H]]. rewrite invoke_from_run in H.
  destruct (run P k f values (heap s)) as [[vs t]|err];[|discriminate].
  injection H as Last. subst mid. apply Next.
Qed.
Lemma producer m o k f rest s :
  list_site f = true -> use o f = false -> usual o rest = true ->
  Scope m o k
    (Seq (Call [2%nat;3%nat] "env_find" [Var 1;Var 0])
      (Seq (Call [4%nat] f [Var 2;Var 3]) rest)) s.
Proof.
  intros Site No Tail. split;[apply plain;cbn [usual];unfold use;
    change (true && negb (String.eqb o "str_param_sort" && false) = true);
    rewrite andb_false_r;reflexivity|].
  intros mid Keep Run. cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  destruct (run P k "env_find" [locals s 1;locals s 0] (heap s)) as [[vs t]|err] eqn:Find;
    [|discriminate].
  injection Run as Same. subst mid. split;[|intros;apply plain;exact Tail].
  intros args Eval _. cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst args.
  split;[split|intro Yes;congruence].
  - intros _ Live. exact (row_transfer _ _ _ Keep (found _ _ _ _ _ _ Find Live)).
  - intro E. subst f. discriminate Site.
Qed.

Lemma guard m o k test rest s :
  (evalC test s = Ok false -> Scope m o k rest s) ->
  Scope m o k (Seq (Ite test (Return [Const (W 0)]) Skip) rest) s.
Proof.
  intro Next. split;[exact (conj I I)|]. intros mid _ Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Cond;cbn [bind evalArgs evalE] in Run;try discriminate.
  injection Run as Eq. subst mid. exact (Next eq_refl).
Qed.
Lemma list_check m o k rest s :
  (locals s 0 <> W 0 -> Row m (locals s 1)) -> usual o rest = true ->
  Scope m o k
    (Seq (Ite (Compare Eq (Var 0) (Const (W 0))) (Return [Const (W 0)]) Skip)
      (Seq (Call [2%nat;3%nat;4%nat] "str_cv" [Var 1])
        (Seq (Ite (Compare Ne (Var 3) (Const (W 1))) (Return [Const (W 0)]) Skip)
          (Seq (Call [5%nat;6%nat] "str_param_sort" [Ld64 136 (Var 2)]) rest)))) s.
Proof.
  intros Ptr Tail. apply guard. intro Live. cbn [evalC evalCmp evalE bind] in Live.
  injection Live as Nonzero. apply X64Words.eqb_false in Nonzero.
  split;[apply plain;cbn [usual];unfold use;
    change (true && negb (String.eqb o "str_param_sort" && false) = true);
    rewrite andb_false_r;reflexivity|].
  intros mid Keep Run. cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  destruct (run P k "str_cv" [locals s 1] (heap s)) as [[vs t]|err] eqn:Call;
    [|discriminate].
  injection Run as Same. subst mid. apply guard. intro One.
  cbn [evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb] in One.
  injection One as Test. apply negb_false_iff in Test. apply X64Words.eqb_spec in Test.
  destruct (header _ _ _ _ _ Call) as [Base Count]. rewrite Test in Count.
  rewrite (load _ _ 136 (add (locals s 1) (W 2)) Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 (add (locals s 1) (W 3)) Keep (or_introl eq_refl)) in Count.
  split;[|intros;apply plain;exact Tail]. intros args Eval Here.
  cbn [evalArgs evalE bind setLocs setLoc locals heap Nat.eqb] in Eval.
  destruct (ld64 t (tier0 136) (hd (W 0) vs)) as [n|err] eqn:Read;[|discriminate].
  injection Eval as Eq. subst args.
  split;[split|intro Impossible;
    change (String.eqb o "str_param_sort" && false = true) in Impossible;
    rewrite andb_false_r in Impossible;discriminate Impossible].
  - intro Impossible. discriminate Impossible.
  - intros _. exists (locals s 1),(hd (W 0) vs).
    change (Frame m t) in Here. rewrite (load _ _ 136 _ Here (or_introl eq_refl)) in Read.
    exact (conj (Ptr Nonzero) (conj Base (conj Count Read))).
Qed.
Lemma sort m k s : RowParameter m (locals s 0) ->
  Scope m "str_param_sort" k (body AguaCheckerSourceFn1550) s.
Proof.
  intro Value. cbn [body AguaCheckerSourceFn1550].
  split;[|intros;apply plain;reflexivity]. intros vs Eval _.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst vs.
  split;[apply default_input;reflexivity|intros _;exact Value].
Qed.

Local Ltac supply :=
  apply skip_call;[reflexivity|intros ? ?];apply producer;reflexivity.
Local Ltac check_list Args :=
  apply list_check;[exact (proj1 Args eq_refl)|reflexivity].
Lemma bodies m o fd k t vs :
  lookup P o = Some fd -> input m o vs ->
  Scope m o k (body fd) (State t (localsInit vs)).
Proof.
  intros Lookup Args. destruct (special o) eqn:E.
  2: { apply plain. exact (closed _ checked _ _ Lookup E). }
  unfold special in E. apply existsb_exists in E as [f [Sites Same]].
  apply String.eqb_eq in Same. subst o.
  destruct Sites as [F|[F|[F|[F|[F|[F|[F|[]]]]]]]];subst f.
  - rewrite third in Lookup. injection Lookup as H. subst fd.
    cbn [body AguaCheckerSourceFn1554]. supply.
  - rewrite fourth in Lookup. injection Lookup as H. subst fd.
    cbn [body AguaCheckerSourceFn1555]. supply.
  - rewrite fifth in Lookup. injection Lookup as H. subst fd.
    cbn [body AguaCheckerSourceFn1556]. supply.
  - rewrite list_code in Lookup. injection Lookup as H. subst fd.
    cbn [body AguaCheckerSourceFn0925]. check_list Args.
  - rewrite nil_code in Lookup. injection Lookup as H. subst fd.
    cbn [body AguaCheckerSourceFn0924]. check_list Args.
  - rewrite cons_code in Lookup. injection Lookup as H. subst fd.
    cbn [body AguaCheckerSourceFn0923]. check_list Args.
  - rewrite sort_code in Lookup. injection Lookup as H. subst fd.
    apply sort. exact (proj2 Args eq_refl).
Qed.
Definition AtFuel m o n c s := match n with O => True | Datatypes.S k => Scope m o k c s end.
Lemma path root fuel args m owner n c s :
  active root = true -> ordinary root = true ->
  Reach root fuel args m owner n c s -> AtFuel m owner n c s.
Proof.
  intros Good No Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|].
    exact (bodies m root fd k m args Lookup (default_input m root args No)).
  - exact (proj1 IH).
  - exact (proj2 IH mid (preserved _ _ _ _ _ _ _ _ Good Path) Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|]. exact (bodies _ _ _ _ _ _ Lookup
      (proj1 (IH vs Args (preserved _ _ _ _ _ _ _ _ Good Path)))).
Qed.
Theorem names root fuel args m :
  active root = true -> ordinary root = true -> Tables m -> Names root fuel args m.
Proof.
  intros Good No Before k s outputs es n Path Args.
  pose proof (preserved _ _ _ _ _ _ _ _ Good Path) as Keep.
  pose proof (path _ _ _ _ _ _ _ _ Good No Path) as Here.
  exact (readable _ _ _ Keep (Before n (proj2 (Here [n] Args Keep) eq_refl))).
Qed.
End AguaLPendingExprNames.
Print Assumptions AguaLPendingExprNames.names AguaLPendingExprNames.tables_preserved.
