(** The six callers of str_ls1 and spn_ls. Each worker path uses
    the argument produced by its immediately preceding call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingPersistentCode
  AguaLPendingLevelMemo AguaLPendingNameFrame AguaLProtectedArray AguaLPendingPinReadLevel
  AguaLPendingTempHandles AguaLPendingTempParamBounds AguaLPendingTempListCopy
  AguaLPendingTempListWalk AguaLPendingTempListStrings AguaLPendingTempListSources
  AguaLPendingTempSliceCalls AguaLPendingParamSlpSites
  AguaCheckerSourcePart028 AguaCheckerSourcePart043 AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListSites.
Local Notation P := AguaCheckerSourceProgram.
Definition special owner := existsb (String.eqb owner)
  ["rec_fire_levels";"sls_memo";"list_nil_ty_ok";"list_cons_ty_ok";"str_ctor_pre";"string_of_list_ty_ok"].
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "spn_ls" || String.eqb f "str_ls1")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Lemma nil_code : lookup P "list_nil_ty_ok" = Some AguaCheckerSourceFn0924.
Proof. reflexivity. Qed.
Lemma cons_code : lookup P "list_cons_ty_ok" = Some AguaCheckerSourceFn0923.
Proof. reflexivity. Qed.
Lemma ctor_code : lookup P "str_ctor_pre" = Some AguaCheckerSourceFn1545.
Proof. reflexivity. Qed.
Lemma string_code : lookup P "string_of_list_ty_ok" = Some AguaCheckerSourceFn1560.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U invoke exec run ld64.

Definition Input f m vs :=
  (f = "spn_ls" -> AguaLPendingTempListCopy.Span m (localsInit vs 0) (localsInit vs 1)) /\
  (f = "str_ls1" -> Low (localsInit vs 0)).
Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : AguaLPendingWorkerGraphCode.ordinary root = true.
Hypothesis Store : AguaLPendingTempParamBounds.Store initial.
Hypothesis Pin : Low (AguaLPendingLevelMemo.pinned initial).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      site owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs -> Input f (heap s) vs
  | _ => True
  end.
Lemma plain owner k c s : quiet c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A0 B]. split;[exact (IHa _ _ A0)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A0 B]. exact (conj (IHa _ _ A0) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intros vs _. split;intro Eq;subst f;discriminate Safe.
Qed.

Local Ltac skip_prefix :=
  let t := fresh "after" in split;[apply plain;reflexivity|intros t _ _].
Local Ltac many Fact :=
  let t := fresh "after" in let Run := fresh "Run" in
  split;[apply plain;reflexivity|intros t Run _];
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & Eval & Call & Last);
  cbn [evalArgs evalE bind] in Eval;injection Eval as Eq;subst args t;
  pose proof (proj2 (Fact _ _ _ _ _ Call)) as Filled;
  intros vs Args;cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb] in Args;
  injection Args as Values;subst vs;split;[intros _|discriminate];
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call);exact (AguaLPendingTempListWalk.narrow _ _ _ Filled).
Lemma recursor owner k s : Scope owner k (body AguaCheckerSourceFn1397) s.
Proof.
  cbn [body AguaCheckerSourceFn1397]. do 3 skip_prefix.
  split;[|intros;apply plain;reflexivity]. split.
  - do 2 skip_prefix. many AguaLPendingTempListWalk.sle.
  - do 2 skip_prefix. many AguaLPendingTempListWalk.slp.
Qed.
Lemma memo owner k s : Scope owner k (body AguaCheckerSourceFn1525) s.
Proof.
  cbn [body AguaCheckerSourceFn1525]. do 6 skip_prefix.
  split;[apply plain;reflexivity|]. intros t Run _.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & Eval & Call & Last).
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst args t.
  pose proof (proj2 (AguaLPendingTempListWalk.sls _ _ _ _ _ Call)) as Filled.
  split;[|intros;apply plain;reflexivity]. intros vs Args.
  cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb] in Args.
  injection Args as Values. subst vs. split;[intros _|discriminate].
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call). exact (AguaLPendingTempListWalk.narrow _ _ _ Filled).
Qed.
Lemma finish owner k s x outputs tail :
  Low (locals s x) -> quiet tail = true ->
  Scope owner k (Seq (Call outputs "str_ls1" [Var x]) tail) s.
Proof.
  intros Good Clear. split;[|intros;apply plain;exact Clear]. intros vs Eval.
  change (Ok [locals s x] = Ok vs) in Eval. injection Eval as Eq. subst vs.
  split;[discriminate|intros _;exact Good].
Qed.
Lemma parameter owner k s args outputs tail :
  quiet tail = true ->
  Scope owner k (Seq (Call [5%nat;6%nat] "str_param_sort" args)
    (Seq (Call outputs "str_ls1" [Var 5]) tail)) s.
Proof.
  intro Quiet. split;[apply plain;reflexivity|]. intros t Run Path.
  exact (finish _ _ _ _ _ _ (AguaLPendingTempListStrings.from_param _ _ _ _ Root Store
    _ _ _ _ _ Path Run) Quiet).
Qed.
Lemma pin owner k s x outputs tail :
  quiet tail = true ->
  Scope owner k (Seq (Call [x] "pin_word" [Const (W 53)])
    (Seq (Call outputs "str_ls1" [Var x]) tail)) s.
Proof.
  intro Quiet. split;[apply plain;reflexivity|]. intros t Run Path.
  exact (finish _ _ _ _ _ _ (AguaLPendingTempListStrings.from_pin _ _ _ _ Root Pin
    _ _ _ _ _ Path Run) Quiet).
Qed.
Definition At owner n c s := match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma enter f n fd s : lookup P f = Some fd -> At f n (body fd) s.
Proof.
  intro Find. destruct n as [|k];[exact I|].
  pose proof (closed _ checked _ _ Find) as Which.
  apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
  unfold special in Special. apply existsb_exists in Special.
  destruct Special as (name & InNames & Match). apply String.eqb_eq in Match. subst f.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]; subst name.
  - rewrite AguaLPendingParamSlpSites.levels_code in Find. injection Find as Eq. subst fd.
    exact (recursor _ _ _).
  - rewrite AguaLPendingTempSliceCalls.sls_memo_code in Find. injection Find as Eq. subst fd.
    exact (memo _ _ _).
  - rewrite nil_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn0924]. do 3 skip_prefix. apply parameter. reflexivity.
  - rewrite cons_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn0923]. do 3 skip_prefix. apply parameter. reflexivity.
  - rewrite ctor_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn1545]. apply pin. reflexivity.
  - rewrite string_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn1560]. do 3 skip_prefix. apply pin. reflexivity.
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - exact (enter _ _ _ _ Lookup).
Qed.
Theorem sources : AguaLPendingTempListSources.Sources root fuel actual initial.
Proof.
  split;intros owner k outputs args s vs Path Eval.
  - exact (proj1 (path _ _ _ _ Path _ Eval) eq_refl).
  - exact (proj2 (path _ _ _ _ Path _ Eval) eq_refl).
Qed.
End Root.
End AguaLPendingTempListSites.
Print Assumptions AguaLPendingTempListSites.sources.
