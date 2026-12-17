(** Follow the successful prefix up to publication of each new list.
    The cursor guards and upper-capacity invariant justify the recursive
    copy. A one-word publication uses the actual str_ls1 argument. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingPoolLists AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaLPendingPersistentCode AguaLPendingWorkerPoolCursor
  AguaLPendingTempListPublish AguaLPendingTempListCopy AguaLPendingTempListFresh
  AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingPoolLists
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListProducers.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_ls")
  | _ => true
  end.
Local Notation special := AguaLPendingTempListPublish.producer.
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


Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => f = "intern_ls" ->
      forall o n, evalArgs es s = Ok [o;n] -> Payload (heap s) o n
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

Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac proceed t H := split;[apply trivial;reflexivity|];intros t H.
Local Ltac next t H :=
  let Eq := fresh "Eq" in reduce_body H; injection H as Eq; subst t.
Local Ltac begin_read m H t :=
  reduce_body H;
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read;
    reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; next t H.

(** Extract each successful guard from its actual step before
    reducing expressions. Intermediate assignments can then be
    evaluated by conversion, independently of the syntax left by cbn. *)
Local Lemma pass k test tail s :
  (evalC test s = Ok false -> Scope k tail s) ->
  Scope k (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test; cbn [step evalE bind] in Run;
    [discriminate Run| |discriminate Run].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Local Lemma copied k tail s :
  (forall ws mid,
    run P k "spn_pool" [locals s 0;locals s 2;locals s 1] (heap s) = Ok (ws,mid) ->
    Scope k tail (setLocs (State mid (locals s)) [3%nat] ws)) ->
  Scope k (Seq (Call [3%nat] "spn_pool" [Var 0;Var 2;Var 1]) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step evalArgs evalE bind] in Run.
  rewrite invoke_from_run in Run.
  destruct (run P k "spn_pool" [locals s 0;locals s 2;locals s 1] (heap s))
    as [[ws mid]|err] eqn:Call; [|discriminate Run].
  injection Run as End. subst t. apply (Later ws mid). first [exact Call | reflexivity].
Qed.

Local Lemma stored k tag index e tail s tier slot x :
  evalE tag s = Ok tier -> evalE index s = Ok slot -> evalE e s = Ok x ->
  (bound slot (words (heap s) (tierA 0 tier)) = true ->
   Scope k tail (setHeap s (set64 (heap s) (tierA 0 tier) slot x))) ->
  Scope k (Seq (St64T 0 tag index e) tail) s.
Proof.
  intros Tag Index Value Later. proceed t Run. cbn [step] in Run.
  rewrite Tag,Index,Value in Run. cbn [bind] in Run.
  destruct (bound slot (words (heap s) (tierA 0 tier))) eqn:Room; [|discriminate Run].
  injection Run as End. subst t. apply Later. first [exact Room | reflexivity].
Qed.

Local Lemma committed k e tail s x :
  evalE e s = Ok x ->
  Scope k tail (setHeap s (set64 (heap s) (tier0 1) (W 0) x)) ->
  Scope k (Seq (St64 1 (Const (W 0)) e) tail) s.
Proof.
  intros Value Later. proceed t Run. cbn [step] in Run. rewrite Value in Run.
  cbn [evalE bind] in Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))); [|discriminate Run].
  injection Run as End. subst t. exact Later.
Qed.

Local Lemma delivered k outputs es tail s o n :
  quiet tail = true -> evalArgs es s = Ok [o;n] ->
  Payload (heap s) o n ->
  Scope k (Seq (Call outputs "intern_ls" es) tail) s.
Proof.
  intros Quiet Eval Fit. split;[|intros;apply trivial;exact Quiet].
  intros _ a b Actual. rewrite Eval in Actual. injection Actual as A B. subst a b. exact Fit.
Qed.

Lemma many k m args :
  AguaLPendingWorkerPoolCursor.Hot m ->
  AguaLPendingTempListCopy.Span m (localsInit args 0) (localsInit args 1) ->
  Scope k (body AguaCheckerSourceFn1531) (State m (localsInit args)).
Proof.
  intros [Small Hot] Vector. cbn [body AguaCheckerSourceFn1531].
  proceed a StepA. begin_read m StepA a. proceed b StepB. next b StepB. proceed c StepC. next c StepC.
  apply pass. intro Test1.
  change (Ok (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m))) =
    Ok false) in Test1.
  injection Test1 as First. apply Z.ltb_ge in First.
  apply pass. intro Test2.
  change (Ok (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <?
    U (localsInit args 1)) = Ok false) in Test2.
  injection Test2 as Second. apply Z.ltb_ge in Second.
  pose proof (fit m (poolTop m) (localsInit args 1) Small (proj1 Hot) First Second) as Bound.
  assert (Room : U (poolIndex (poolTop m)) + U (localsInit args 1) < 1099511627776).
  { change (capacity m < 1099511627776) in Small. lia. }
  apply copied. intros ws mid Write.
  change (run P k "spn_pool" [localsInit args 0;poolTop m;localsInit args 1] m = Ok (ws,mid)) in Write.
  apply committed with (x := add (poolTop m) (localsInit args 1)); [reflexivity|].
  apply delivered with (o := poolTop m) (n := localsInit args 1); [reflexivity|reflexivity|].
  change (Payload (set64 mid (tier0 1) (W 0) (add (poolTop m) (localsInit args 1)))
    (poolTop m) (localsInit args 1)).
  apply AguaLPendingTempListCopy.publish.
  exact (AguaLPendingTempListCopy.copy _ _ _ _ _ _ _ (proj1 Hot) Room Write Vector).
Qed.

Lemma one k m args :
  AguaLPendingWorkerPoolCursor.Hot m -> Low (localsInit args 0) ->
  Scope k (body AguaCheckerSourceFn1549) (State m (localsInit args)).
Proof.
  intros [_ Hot] Narrow. cbn [body AguaCheckerSourceFn1549].
  proceed a StepA. begin_read m StepA a. proceed b StepB. next b StepB. proceed c StepC. next c StepC.
  apply pass. intros _.
  apply stored with (tier := poolTier (poolTop m)) (slot := poolIndex (poolTop m))
    (x := localsInit args 0).
  - reflexivity.
  - change (Ok (sub (poolTop m) (evalBin BShl (poolTier (poolTop m)) (W 40))) =
      Ok (poolIndex (poolTop m))).
    rewrite (offset (poolTop m) (proj1 Hot)). reflexivity.
  - reflexivity.
  - intro Room.
    change (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true) in Room.
    apply committed with (x := add (poolTop m) (W 1)); [reflexivity|].
    apply delivered with (o := poolTop m) (n := W 1); [reflexivity|reflexivity|].
    exact (AguaLPendingTempListCopy.single m (poolTop m) (localsInit args 0)
      (add (poolTop m) (W 1)) Narrow Room).
Qed.
End AguaLPendingTempListProducers.
Print Assumptions AguaLPendingTempListProducers.many.
Print Assumptions AguaLPendingTempListProducers.one.
