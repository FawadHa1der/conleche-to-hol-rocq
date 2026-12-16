(** Check the six worker procedures that consume sort keys. Three
    further procedures return level handles for the substitution route.
    The continuation of a call receives its graph and result facts only
    after successful execution. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects AguaLPendingLqPath
  AguaLPendingChildRead AguaLPendingChildScope AguaLPendingKeyValues
  AguaLPendingMemoSortHits AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyScope.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module V := AguaLPendingKeyValues.
Module M := AguaLPendingMemoSortHits.

Definition returns f := String.eqb f "lv_intern" || String.eqb f "lv_sub_int" ||
  String.eqb f "sl_memo".
Definition special f := existsb (String.eqb f)
  ["infer_body";"infer_body_io";"infer_forall_io";"infer_pis_leaf";
   "lp_go";"str_param_sort";"lv_intern";"lv_sub_int";"sl_memo"].
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_sort")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e =>
  (negb (ordinary (fst e)) || special (fst e) ||
      (negb (returns (fst e)) && quiet (body (snd e)))) &&
  (negb (hidden (fst e)) || quiet (body (snd e)))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  (ordinary f = true -> special f || (negb (returns f) && quiet (body fd)) = true) /\
  (hidden f = true -> quiet (body fd) = true).
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    apply andb_true_iff in Head as [A B]. split.
    + intro Yes. rewrite Yes in A. exact A.
    + intro Yes. rewrite Yes in B. exact B.
  - exact (IH Tail owner fd Lookup).
Qed.

Lemma leaf_returns f : AguaLPendingWorkerGraphCode.leaf f = true -> returns f = false.
Proof.
  intro Main. destruct (returns f) eqn:E;[|reflexivity].
  unfold returns in E. apply orb_true_iff in E as [Pair|Memo].
  - apply orb_true_iff in Pair as [Intern|Sub];[apply String.eqb_eq in Intern|apply String.eqb_eq in Sub];
      subst f;discriminate.
  - apply String.eqb_eq in Memo. subst f. discriminate.
Qed.

Local Opaque AguaCheckerSourceProgram W U exec invoke ld64.
Definition Params root fuel args initial owner :=
  forall k s outputs es n,
    Reach root fuel args initial owner (Datatypes.S k) (Call outputs "intern_param" es) s ->
    evalArgs es s = Ok [n] -> V.Named (heap s) n.
Definition Inputs root fuel args initial :=
  Params root fuel args initial "str_param_sort" /\
  Params root fuel args initial "lv_intern" /\
  M.Hits root fuel args initial.
Definition NameAt owner f m values :=
  f = "intern_param" -> (owner = "str_param_sort" \/ owner = "lv_intern") ->
  forall x, values = [x] -> V.Named m x.
Definition HitAt owner es s :=
  owner = "sl_memo" -> es = [M.payload] -> forall x,
    ld64 (heap s) (tier0 53) (M.address s) = Ok x -> Readable (heap s) x.
Lemma name_at root fuel args initial owner k xs f es s values :
  Inputs root fuel args initial ->
  Reach root fuel args initial owner (Datatypes.S k) (Call xs f es) s ->
  evalArgs es s = Ok values -> NameAt owner f (heap s) values.
Proof.
  intros [StringParam [LevelParam _]] Site Eval Eq [Who|Who] x Same;
    subst values f owner; [exact (StringParam _ _ _ _ _ Site Eval)|exact (LevelParam _ _ _ _ _ Site Eval)].
Qed.
Lemma hit_at root fuel args initial owner k es s :
  Inputs root fuel args initial ->
  Reach root fuel args initial owner (Datatypes.S k) (Return es) s ->
  HitAt owner es s.
Proof.
  intros [_ [_ Hits]] Site Who Eq x Load. subst owner es. exact (Hits _ _ _ Site Load).
Qed.

Definition Result f vs m := returns f = true -> Readable m (hd (W 0) vs).
Definition Tail owner (_:state) := returns owner = false.
Definition Exit owner (Q B:state -> Prop) r t := match r with
  | Normal => Q t
  | Broke => B t
  | Returned vs => Result owner vs (heap t)
  end.
Lemma finish owner r t :
  Exit owner (Tail owner) (Tail owner) r t -> Result owner (retVal r) (heap t).
Proof. destruct r;cbn [Exit Tail];[intros A B;congruence|intros A B;congruence|exact (fun H => H)]. Qed.

Definition Arg f es s := f = "intern_sort" ->
  forall x, evalArgs es s = Ok [x] -> Readable (heap s) x.

Fixpoint Scope (owner:string) (k:nat) (c:stmt) (s:state) (Q B:state -> Prop) {struct c} : Prop :=
  match c with
  | Seq a b => Scope owner k a s (fun u => Scope owner k b u Q B) B
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope owner k a s Q B else Scope owner k b s Q B
  | While test a => exists Inv:state -> Prop, Inv s /\
      forall j u, Inv u ->
        (evalC test u = Ok true -> Scope owner j a u Inv Q) /\
        (evalC test u = Ok false -> Q u)
  | Call xs f es => Arg f es s /\
      forall values replies t,
        evalArgs es s = Ok values ->
        invoke P (exec P k) f values s = Ok (replies,t) ->
        C.Post (heap s) (heap t) -> Result f replies (heap t) ->
        NameAt owner f (heap s) values -> Q (setLocs t xs replies)
  | Return es => forall vs, evalArgs es s = Ok vs -> HitAt owner es s -> Result owner vs (heap s)
  | _ => forall r t, step P (exec P k) c s = Ok (r,t) ->
      C.Post (heap s) (heap t) -> D.Supply owner c s -> Exit owner Q B r t
  end.
Definition At owner n c s (Q B:state -> Prop) :=
  match n with O => True | Datatypes.S k => Scope owner k c s Q B end.

Lemma free owner k c s (Q B:state -> Prop) :
  returns owner = false -> quiet c = true ->
  (forall t, Q t) -> (forall t, B t) -> Scope owner k c s Q B.
Proof.
  revert k s Q B. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Q B Other Quiet Next Stop;
    try (intros flag t _ _ _;destruct flag;[apply Next|apply Stop|intro H;congruence]).
  - apply andb_true_iff in Quiet as [Left Right].
    exact (IHa k s (fun u => Scope owner k b u Q B) B Other Left
      (fun u => IHb k u Q B Other Right Next Stop) Stop).
  - apply andb_true_iff in Quiet as [Left Right].
    intros [|] _;[exact (IHa k s Q B Other Left Next Stop)|exact (IHb k s Q B Other Right Next Stop)].
  - exists (fun _:state => True). split;[exact I|]. intros j u _. split.
    + intros _. exact (IHa j u (fun _ => True) Q Other Quiet (fun _ => I) Next).
    + intros _. exact (Next u).
  - intros vs _ _ H. congruence.
  - split;[intro Same;subst f;discriminate Quiet|intros;apply Next].
Qed.
End AguaLPendingKeyScope.
