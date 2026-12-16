(** Discharge the four remaining ordinary owners of level interner calls
    from executed tests, record loads and the pis array at loop entry. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphEffects AguaLPendingWorkerLevelSites AguaLPendingExprRows
  AguaLPendingChildRead AguaLPendingChildScope AguaLPendingChildFold
  AguaCheckerSourcePart023 AguaCheckerSourcePart024 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingChildScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildLevelSites.
Local Notation P := AguaCheckerSourceProgram.
Module L := AguaLPendingWorkerLevelSites.
Module R := AguaLPendingExprRows.
Module C := AguaLPendingChildRead.
Module F := AguaLPendingChildFold.
Lemma body_code : lookup P "infer_body" = Some AguaCheckerSourceFn0757.
Proof. reflexivity. Qed.
Lemma io_code : lookup P "infer_body_io" = Some AguaCheckerSourceFn0758.
Proof. reflexivity. Qed.
Lemma forall_code : lookup P "infer_forall_io" = Some AguaCheckerSourceFn0761.
Proof. reflexivity. Qed.
Lemma pis_code : lookup P "infer_pis_leaf" = Some AguaCheckerSourceFn0771.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add ld64 ldc run exec invoke X64Words.eqb.
Lemma call owner k xs f args b s :
  L.child f = false ->
  (forall values vs t, evalArgs args s = Ok values ->
   run P k f values (heap s) = Ok (vs,t) ->
   C.Post (heap s) t ->
   Scope owner k b (setLocs (State t (locals s)) xs vs)) ->
  Scope owner k (Seq (Call xs f args) b) s.
Proof.
  intros Quiet Next. split;[apply free;cbn [L.free];rewrite Quiet;reflexivity|].
  intros mid Run After _. cbn [step] in Run. destruct (bind_ok Run) as [values [Args H]].
  rewrite invoke_from_run in H.
  destruct (run P k f values (heap s)) as [[vs t]|err] eqn:Call;[|discriminate].
  injection H as Last. subst mid. rewrite setLocs_heap in After.
  exact (Next _ _ _ Args Call After).
Qed.
Lemma assign owner k x e b s :
  (forall v, evalE e s = Ok v -> Scope owner k b (setLoc s x v)) ->
  Scope owner k (Seq (Assign x e) b) s.
Proof.
  intro Next. split;[exact I|]. intros mid Run _ _. cbn [step] in Run.
  destruct (bind_ok Run) as [v [Read End]]. injection End as Last. subst mid. now apply Next.
Qed.
Lemma guard owner k test reason b s :
  (evalC test s = Ok false -> Scope owner k b s) ->
  Scope owner k (Seq (Ite test (Stop (Const reason)) Skip) b) s.
Proof.
  intro Next. split;[apply free;reflexivity|].
  intros mid Run _ _. cbn [step evalE] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test;cbn [bind] in Run;try discriminate.
  injection Run as Last. subst mid. exact (Next eq_refl).
Qed.
Lemma ensured k xs m vs t :
  run P k "ensure_sort" xs m = Ok (vs,t) -> C.Post m t -> Readable t (hd (W 0) vs).
Proof.
  intros Run [[Sorts _] _].
  destruct (C.ensure _ _ _ _ _ (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (u & i & Row). exact (Sorts u i _ Row).
Qed.

(** Both infer_body variants require the sort tag before calling
    intern_succ. The other branches have no child sites. *)
Lemma inference owner k s tail rest :
  L.free tail = true -> L.free rest = true ->
  Scope owner k
    (Seq (Call [4%nat;5%nat;6%nat;7%nat] "e_view" [Var 3])
      (Seq (Ite (Compare Eq (Var 4) (Const (W 2)))
        (Seq (Call [8%nat] "intern_succ" [Var 5]) tail) Skip) rest)) s.
Proof.
  intros Tail Rest. apply call;[reflexivity|]. intros values vs t Args Run After.
  change (Ok [locals s 3] = Ok values) in Args. injection Args as Eq. subst values.
  split; [|intros;apply free;exact Rest]. intros [|] Test;[|exact I].
  change (Ok (X64Words.eqb (hd (W 0) vs) (W 2)) = Ok true) in Test.
  injection Test as Tag. apply X64Words.eqb_spec in Tag.
  destruct (R.viewed _ _ _ _ _ Tag Run) as (Same & u & i & Row). subst t.
  split;[|intros;apply free;exact Tail].
  intros _ xs Eval. change (Ok [hd (W 0) (tl vs)] = Ok xs) in Eval.
  injection Eval as Values. subst xs. intros x [Eq|[]]. subst x.
  exact (C.physical _ _ (proj1 After) (proj1 (proj1 After) u i _ Row)).
Qed.

(** The first imax child is loaded from the guarded row after whnf.
    It remains readable after intern_fvar, inst1, infer_io and ensure_sort.
    The second child is precisely the result of ensure_sort. *)
Lemma forall_io k s : Scope "infer_forall_io" k (body AguaCheckerSourceFn0761) s.
Proof.
  cbn [body AguaCheckerSourceFn0761].
  apply guard. intros _. apply call;[reflexivity|]. intros a0 r0 t0 _ _ _.
  apply call;[reflexivity|]. intros whargs vs m _ _ After.
  apply guard. intros _. apply assign. intros u Tier.
  change (Ok (R.Tier (hd (W 0) vs)) = Ok u) in Tier. injection Tier as T. subst u.
  apply assign. intros i _. apply guard. intros Open. apply guard. intros Count.
  apply assign. intros x Load.
  pose proof (R.row m (hd (W 0) vs) i x Open Count Load) as Row.
  pose proof (proj1 (proj1 After) _ _ _ Row) as A.
  apply call;[reflexivity|]. intros fa fr a _ _ Fvar.
  apply call;[reflexivity|]. intros ia ir b _ _ Inst.
  apply call;[reflexivity|]. intros na nr c _ _ Infer.
  apply call;[reflexivity|]. intros args replies t _ Ensure Final.
  pose proof (C.chain m b t (C.chain m a b Fvar Inst) (C.chain b c t Infer Final)) as Keep.
  pose proof (C.preserve _ _ _ (proj1 After) Keep A) as First.
  pose proof (ensured k args c replies t Ensure Final) as Second.
  split;[|intros;apply free;reflexivity].
  intros _ xs Eval. change (Ok [x;hd (W 0) replies] = Ok xs) in Eval.
  injection Eval as Values. subst xs.
  intros h [Eq|[Eq|[]]];subst h;
    [exact (C.physical _ _ (proj1 Final) First)|exact (C.physical _ _ (proj1 Final) Second)].
Qed.

Lemma fold k s tail :
  L.free tail = true -> C.Good (heap s) -> Readable (heap s) (locals s 9) ->
  Scope "infer_pis_leaf" k
    (Seq (Assign 10 (Var 4)) (Seq (While F.Guard F.Body) tail)) s.
Proof.
  intros Quiet Before Acc. split;[exact I|]. intros mid Run _ Supply.
  change (Ok (Normal,setLoc s 10 (locals s 4)) = Ok (Normal,mid)) in Run.
  injection Run as Last. subst mid. split;[|intros;apply free;exact Quiet].
  exists F.Invariant. split;[exact (F.start s Before Acc (Supply eq_refl eq_refl))|].
  intros j u Inv Guard. split.
  - split;[exact I|]. intros w Prefix _ _ _ xs Args.
    exact (F.values j u w xs Inv Guard Prefix Args).
  - intros t. exact (F.next j u t Inv Guard).
Qed.
Lemma pis k s : Scope "infer_pis_leaf" k (body AguaCheckerSourceFn0771) s.
Proof.
  cbn [body AguaCheckerSourceFn0771].
  apply call;[reflexivity|]. intros a0 r0 t0 _ _ _.
  apply call;[reflexivity|]. intros a1 r1 t1 _ _ _.
  apply call;[reflexivity|]. intros xs vs t _ Ensure After.
  apply fold;[reflexivity|exact (proj1 After)|exact (ensured _ _ _ _ _ Ensure After)].
Qed.

Lemma enter f n fd s :
  ordinary f = true -> lookup P f = Some fd -> C.Good (heap s) ->
  At f n (body fd) s.
Proof.
  intros Active Find [_ [y Seen]]. destruct n as [|k];[exact I|].
  destruct (L.enter f (Datatypes.S k) fd s y Active Find Seen) as [Needed|Legacy];
    [|exact (old _ _ _ _ Legacy)].
  unfold L.needed in Needed. apply existsb_exists in Needed.
  destruct Needed as (name & InNames & Match). apply String.eqb_eq in Match. subst f.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[]]]]]; subst name.
  - rewrite body_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn0757]. apply inference;reflexivity.
  - rewrite io_code in Find. injection Find as Eq. subst fd.
    cbn [At body AguaCheckerSourceFn0758]. apply inference;reflexivity.
  - rewrite forall_code in Find. injection Find as Eq. subst fd. exact (forall_io k s).
  - rewrite pis_code in Find. injection Find as Eq. subst fd. exact (pis k s).
Qed.
End AguaLPendingChildLevelSites.
Print Assumptions AguaLPendingChildLevelSites.enter.
