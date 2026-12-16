(** In the two body readers and the forall reader, successors and imax
    results consume the decoded sort levels. In the reverse pis fold,
    each imax replaces the accumulator and preserves the unread array. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBceState AguaLEnvPromoteCv AguaLArenaSchemas AguaLArenaExtraConstructorFrame
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerGraphEffects AguaLPendingExprRows
  AguaLPendingChildRead AguaLPendingChildFold AguaLPendingChildScope AguaLPendingChildLevelSites
  AguaLPendingKeyValues AguaLPendingKeyScope AguaLPendingKeySites
  AguaCheckerSourcePart023 AguaCheckerSourcePart024 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLArenaExtraConstructorFrame AguaLPendingWorkerGraphEffects
  AguaLPendingKeyScope AguaLPendingKeySites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyInference.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module L := AguaLPendingChildLevelSites.
Module R := AguaLPendingExprRows.
Module F := AguaLPendingChildFold.
Module K := AguaLPendingKeyScope.
Module V := AguaLPendingKeyValues.
Local Opaque AguaCheckerSourceProgram W U add sub ld64 exec invoke run X64Words.eqb.

Lemma inference owner k s xs tail rest :
  returns owner = false -> quiet tail = true -> quiet rest = true ->
  Scope owner k
    (Seq (Call [4%nat;5%nat;6%nat;7%nat] "e_view" [Var 3])
      (Seq (Ite (Compare Eq (Var 4) (Const (W 2)))
        (Seq (Call [8%nat] "intern_succ" [Var 5])
          (Seq (Call xs "intern_sort" [Var 8]) tail)) Skip) rest))
    s (Tail owner) (Tail owner).
Proof.
  intros Other TailClear RestClear.
  do_call. intros values vs t Args Run After _ _.
  change (Ok [locals s 3] = Ok values) in Args. injection Args as Eq. subst values.
  assert (Clear : forall u, Scope owner k rest u (Tail owner) (Tail owner)).
  { intro u. apply free;[exact Other|exact RestClear|intros;exact Other|intros;exact Other]. }
  do_branch;[intro Test|intros;apply Clear].
  change (Ok (X64Words.eqb (hd (W 0) vs) (W 2)) = Ok true) in Test.
  injection Test as Tag. apply X64Words.eqb_spec in Tag.
  destruct (R.viewed _ _ _ _ _ Tag Run) as (Same & u & i & Row). subst t.
  sequence. apply succ;[exact (proj1 After)|exact (proj1 (proj1 After) u i _ Row)|].
  cbv beta. intros reply m _ Read. sequence. apply sort;[exact Read|].
  cbv beta. intro w. apply free;[exact Other|exact TailClear|exact Clear|intros;exact Other].
Qed.

Lemma forall_io k s :
  Scope "infer_forall_io" k (body AguaCheckerSourceFn0761) s
    (Tail "infer_forall_io") (Tail "infer_forall_io").
Proof.
  cbn [body AguaCheckerSourceFn0761].
  do_guard. intros _. do_call. intros firstArgs firstReply firstHeap _ _ _ _ _.
  do_call. intros ? vs m _ _ After _ _.
  do_guard. intros _. do_assign. intros u Tier _.
  change (Ok (R.Tier (hd (W 0) vs)) = Ok u) in Tier. injection Tier as T. subst u.
  do_assign. intros i _ _. do_guard. intros Open. do_guard. intros Count.
  do_assign. intros x Load _.
  pose proof (R.row m (hd (W 0) vs) i x Open Count Load) as Row.
  pose proof (proj1 (proj1 After) _ _ _ Row) as A.
  do_call. intros ? ? a _ _ Fvar _ _.
  do_call. intros ? ? b _ _ Inst _ _.
  do_call. intros ? ? c _ _ Infer _ _.
  do_call. intros args replies t _ Ensure Final _ _.
  pose proof (C.chain m b t (C.chain m a b Fvar Inst) (C.chain b c t Infer Final)) as Keep.
  pose proof (C.preserve _ _ _ (proj1 After) Keep A) as First.
  pose proof (L.ensured k args c replies t Ensure Final) as Second.
  sequence. apply pair;[right;reflexivity|exact (proj1 Final)|exact First|exact Second|].
  cbv beta. intros vs' m' _ Read. do_sort Read.
Qed.

Definition Inv s :=
  C.Good (heap s) /\ Readable (heap s) (locals s 9) /\
  forall i x, U i < U (locals s 10) ->
    ld64 (heap s) (tier0 145) (add (locals s 6) i) = Ok x -> Readable (heap s) x.

Lemma iteration k s (Q:state -> Prop) :
  Inv s -> evalC F.Guard s = Ok true ->
  Scope "infer_pis_leaf" k F.Body s Inv Q.
Proof.
  intros [Before [Acc Fields]] Test.
  change (Scope "infer_pis_leaf" k F.Dec s
    (fun u => Scope "infer_pis_leaf" k (Call [9%nat] "intern_imax" F.Args) u Inv Q) Q).
  unfold F.Dec. apply assign. intros v Dec _.
  change (Ok (F.index s) = Ok v) in Dec. injection Dec as Same. subst v.
  apply call;[discriminate|]. intros values replies t Eval Run After _ _.
  destruct (F.read s _ Eval) as (x & Load & Eq). subst values.
  pose proof (F.decrease _ Test) as Small.
  change (run P k "intern_imax" [x;locals s 9] (heap s) = Ok (replies,t)) in Run.
  pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call.
  pose proof (V.imax k (State (heap s) (localsInit [])) x (locals s 9) replies
    (State t (localsInit [])) Before After (Fields _ _ Small Load) Acc Call) as Next.
  pose proof (AguaLPendingWorkerInternerFrame.frame CIMax k _ _ _ _ eq_refl Call) as Frame.
  assert (Arr : words t (tier0 145) = words (heap s) (tier0 145)).
  { apply (extra_arrays _ _ _ _ Frame);discriminate. }
  split;[exact (proj1 After)|]. split;[exact Next|].
  intros i y Bound Read.
  change (U i < U (F.index s)) in Bound.
  change (ld64 t (tier0 145) (add (locals s 6) i) = Ok y) in Read.
  exact (C.preserve _ _ _ Before After
    (Fields i y (Z.lt_trans _ (U (F.index s)) _ Bound Small) (F.same_array _ _ _ _ Arr Read))).
Qed.

Lemma pis k s :
  Scope "infer_pis_leaf" k (body AguaCheckerSourceFn0771) s
    (Tail "infer_pis_leaf") (Tail "infer_pis_leaf").
Proof.
  cbn [body AguaCheckerSourceFn0771].
  do_call. intros firstArgs firstReply firstHeap _ _ _ _ _.
  do_call. intros nextArgs nextReply nextHeap _ _ _ _ _.
  do_call. intros xs vs t _ Ensure After _ _.
  pose proof (L.ensured _ _ _ _ _ Ensure After) as Acc.
  do_assign. intros v Eval Supply.
  cbn [evalE] in Eval. injection Eval as Eq. subst v.
  sequence. exists Inv. split.
  - exact (conj (proj1 After) (conj Acc (Supply eq_refl eq_refl))).
  - intros j u InvU. split.
    + intro Test. exact (iteration _ _ _ InvU Test).
    + intros _. cbv beta. pose proof (proj1 (proj2 InvU)) as Read. do_sort Read.
Qed.
End AguaLPendingKeyInference.
Print Assumptions AguaLPendingKeyInference.forall_io AguaLPendingKeyInference.pis.
