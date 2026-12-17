(** A successful assignment of a sort key uses a producer reached in
    the worker or an existing row. In particular, a zero-iteration pi
    fold uses its checked ensure_sort result in the unchanged heap.
    The call-site classification follows AguaLPendingTempKeys. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingPersistentCode
  AguaLPendingWorkerLevelSites AguaLPendingChildLevelSites AguaLPendingChildRead
  AguaLPendingChildFold AguaLPendingExprRows AguaLPendingKeyScope
  AguaLPendingNameFrame AguaLProtectedArray AguaLPendingPinReadLevel
  AguaLPendingTempHandles AguaLPendingTempRoute AguaLPendingTempSubPath
  AguaCheckerSourcePart023 AguaCheckerSourcePart024 AguaCheckerSourcePart029
  AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSortOrigins.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildLevelSites.
Module E := AguaLPendingExprRows.
Module F := AguaLPendingChildFold.
Module K := AguaLPendingKeyScope.
Module D := AguaLPendingPinReadLevel.
Module A := AguaLPendingPersistentCode.

Definition special owner := existsb (String.eqb owner)
  ["infer_body";"infer_body_io";"infer_forall_io";"infer_pis_leaf";"lp_go";"str_param_sort"].
Definition check (p:program) :=
  forallb (fun e => negb (A.active (fst e)) ||
    special (fst e) || K.quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  A.active f = true -> special f || K.quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    intro Yes. rewrite Yes in Head. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.

Definition Producer owner f :=
  (f = "intern_succ" /\
    (owner = "infer_body" \/ owner = "infer_body_io" \/ owner = "str_param_sort")) \/
  (f = "intern_imax" /\ (owner = "infer_forall_io" \/ owner = "infer_pis_leaf")) \/
  (f = "sl_memo" /\ owner = "lp_go").
Definition Origin owner m x := Low x \/ (owner = "infer_pis_leaf" /\ exists u i, E.Row m u i x).
Local Opaque AguaCheckerSourceProgram W U ld64 run exec invoke X64Words.eqb.

Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Definition Results := forall owner k x f es s args vs t,
  Producer owner f ->
  site owner (Datatypes.S k) (Call [x] f es) s ->
  evalArgs es s = Ok args ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Low (hd (W 0) vs).
Hypothesis Source : Results.
Lemma stored owner k x f es s t :
  Producer owner f -> site owner (Datatypes.S k) (Call [x] f es) s ->
  step P (exec P k) (Call [x] f es) s = Ok (Normal,t) -> Low (locals t x).
Proof.
  intros Kind Path Run.
  destruct (D.called _ _ _ _ _ _ Run) as (args & vs & u & Eval & Call & Last).
  subst t. cbn [setLocs setLoc locals]. rewrite Nat.eqb_refl.
  exact (Source _ _ _ _ _ _ _ _ _ Kind Path Eval Call).
Qed.

Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      site owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => f = "intern_sort" -> forall x,
      evalArgs es s = Ok [x] -> Origin owner (heap s) x
  | _ => True
  end.
Lemma plain owner k c s : K.quiet c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [K.quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A0 B]. split;[exact (IHa _ _ A0)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A0 B]. exact (conj (IHa _ _ A0) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma finish owner k s x outputs tail :
  Origin owner (heap s) (locals s x) -> K.quiet tail = true ->
  Scope owner k (Seq (Call outputs "intern_sort" [Var x]) tail) s.
Proof.
  intros Good Clear. split;[|intros;apply plain;exact Clear]. intros _ v Eval.
  change (Ok [locals s x] = Ok [v]) in Eval. injection Eval as Eq. subst v. exact Good.
Qed.
Lemma immediate owner k s x f args outputs tail :
  Producer owner f -> K.quiet tail = true ->
  Scope owner k (Seq (Call [x] f args) (Seq (Call outputs "intern_sort" [Var x]) tail)) s.
Proof.
  intros Kind Clear. split.
  - intro Eq. subst f. destruct Kind as [[Bad _]|[[Bad _]|[Bad _]]];discriminate.
  - intros t Run Path. apply finish;[left;exact (stored _ _ _ _ _ _ _ Kind Path Run)|exact Clear].
Qed.

Lemma inference owner k s outputs tail rest :
  Producer owner "intern_succ" -> K.quiet tail = true -> K.quiet rest = true ->
  Scope owner k
    (Seq (Call [4%nat;5%nat;6%nat;7%nat] "e_view" [Var 3])
      (Seq (Ite (Compare Eq (Var 4) (Const (W 2)))
        (Seq (Call [8%nat] "intern_succ" [Var 5])
          (Seq (Call outputs "intern_sort" [Var 8]) tail)) Skip) rest)) s.
Proof.
  intros Kind Tail Rest. split;[apply plain;reflexivity|]. intros mid _ _.
  split;[|intros;apply plain;exact Rest]. split;[apply immediate;assumption|exact I].
Qed.
Lemma parameter k s : Scope "str_param_sort" k (body AguaCheckerSourceFn1550) s.
Proof.
  cbn [body AguaCheckerSourceFn1550].
  split;[apply plain;reflexivity|]. intros mid _ _. apply immediate;[|reflexivity].
  left. split;[reflexivity|right;right;reflexivity].
Qed.
Lemma forall_io k s : Scope "infer_forall_io" k (body AguaCheckerSourceFn0761) s.
Proof.
  cbn [body AguaCheckerSourceFn0761].
  do 13 (split;[apply plain;reflexivity|];intros ? _ _).
  apply immediate;[|reflexivity]. right. left. split;[reflexivity|left;reflexivity].
Qed.
Lemma lp k s : Scope "lp_go" k (body AguaCheckerSourceFn0941) s.
Proof.
  cbn [body AguaCheckerSourceFn0941].
  do 9 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[|intros;apply plain;reflexivity]. split;[|exact I].
  do 2 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros mid Run Path.
  pose proof (stored "lp_go" k 10%nat "sl_memo" _ _ mid
    (or_intror (or_intror (conj eq_refl eq_refl))) Path Run) as Bound.
  split;[apply plain;reflexivity|]. intros u Guard _.
  destruct (AguaLPendingTempRoute.skipped _ _ _ _ _ Guard eq_refl) as [_ Same]. subst u.
  apply finish;[left;exact Bound|reflexivity].
Qed.

Lemma fold k s t :
  Origin "infer_pis_leaf" (heap s) (locals s 9) ->
  site "infer_pis_leaf" k (While F.Guard F.Body) s ->
  exec P k (While F.Guard F.Body) s = Ok (Normal,t) ->
  Origin "infer_pis_leaf" (heap t) (locals t 9).
Proof.
  revert s. induction k as [|k IH];intros s Init Path Run.
  { rewrite exec_zero in Run. discriminate. }
  rewrite exec_unroll in Run. cbn [step] in Run.
  destruct (evalC F.Guard s) as [[|]|err] eqn:Guard; cbn [bind] in Run;[| |discriminate].
  2: { injection Run as Done. subst t. exact Init. }
  destruct (bind_ok Run) as [[flag mid] [Body More]].
  pose proof (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard) as BodyPath.
  change (site "infer_pis_leaf" (Datatypes.S k)
    (Seq F.Dec (Call [9%nat] "intern_imax" F.Args)) s) in BodyPath.
  assert (Dec : step P (exec P k) F.Dec s = Ok (Normal,setLoc s 10 (F.index s))).
  { reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ BodyPath Dec) as CallPath.
  change (step P (exec P k) (Call [9%nat] "intern_imax" F.Args)
    (setLoc s 10 (F.index s)) = Ok (flag,mid)) in Body.
  assert (Signal : flag = Normal).
  { cbn [step] in Body.
    destruct (bind_ok Body) as [xs [_ Next]].
    destruct (bind_ok Next) as [[vs u] [_ Last]]. injection Last as E0 End. congruence. }
  subst flag.
  pose proof (stored "infer_pis_leaf" k 9%nat "intern_imax" F.Args _ mid
    (or_intror (or_introl (conj eq_refl (or_intror eq_refl)))) CallPath Body) as Bound.
  exact (IH mid (or_introl Bound) (@Iterate _ _ _ _ _ _ _ _ _ _ Path Guard Body) More).
Qed.

Lemma pis k s : Scope "infer_pis_leaf" k (body AguaCheckerSourceFn0771) s.
Proof.
  cbn [body AguaCheckerSourceFn0771].
  do 2 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros mid Run _.
  destruct (D.called _ _ _ _ _ _ Run) as (args & replies & u & _ & Ensure & Last).
  pose proof (AguaLPendingChildRead.ensure _ _ _ _ _ Ensure) as Found. subst mid.
  split;[exact I|]. intros a AssignStep _.
  cbn [step evalE bind] in AssignStep. injection AssignStep as Eq. subst a.
  split;[apply plain;reflexivity|]. intros loopEnd Loop Path.
  apply finish;[|reflexivity].
  refine (fold (Datatypes.S k) _ _ _ Path _);[right;split;[reflexivity|exact Found]|]. rewrite exec_unroll. exact Loop.
Qed.

Definition At owner n c s := match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma enter f n fd s : A.active f = true -> lookup P f = Some fd -> At f n (body fd) s.
Proof.
  intros Active Find. destruct n as [|k];[exact I|].
  pose proof (closed _ checked _ _ Find Active) as Which.
  apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
  unfold special in Special. apply existsb_exists in Special.
  destruct Special as (name & InNames & Match). apply String.eqb_eq in Match. subst f.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]; subst name.
  - rewrite C.body_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn0757]. apply inference;[left;split;[reflexivity|left;reflexivity]|reflexivity|reflexivity].
  - rewrite C.io_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn0758]. apply inference;[left;split;[reflexivity|right;left;reflexivity]|reflexivity|reflexivity].
  - rewrite C.forall_code in Find. injection Find as Eq. subst fd. exact (forall_io k s).
  - rewrite C.pis_code in Find. injection Find as Eq. subst fd. exact (pis k s).
  - rewrite AguaLPendingTempSubPath.lp_code in Find. injection Find as Eq. subst fd. exact (lp k s).
  - rewrite AguaLPendingWorkerLevelSites.str_code in Find. injection Find as Eq. subst fd. exact (parameter k s).
Qed.
Lemma path owner n c s : ordinary root = true -> site owner n c s -> At owner n c s.
Proof.
  intro Root. assert (Active : A.active root = true).
  { unfold ordinary in Root. apply andb_true_iff in Root. exact (proj1 Root). }
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Active Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - pose proof (AguaLPendingNameFrame.prefix
      (AguaLProtectedArray.arraySafeb 136 A.active)
      (fun _:mem => True) (AguaLPendingNameFrame.array_closed 136 (or_introl eq_refl))
      (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
      _ _ _ _ _ _ _ _ Active Path) as Enabled.
    exact (enter _ _ _ _ (proj1 Enabled) Lookup).
Qed.

Theorem origin owner k xs es s x :
  ordinary root = true -> site owner (Datatypes.S k) (Call xs "intern_sort" es) s ->
  evalArgs es s = Ok [x] -> Origin owner (heap s) x.
Proof.
  intros Root Path Eval. exact (path _ _ _ _ Root Path eq_refl x Eval).
Qed.
End Root.
End AguaLPendingTempSortOrigins.
Print Assumptions AguaLPendingTempSortOrigins.origin.
