(** infer_forall initializes the first cell. Each iteration in infer_pis
    extends the readable prefix with another checked sort field. The
    entry condition for infer_pis_leaf survives its three nested calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects AguaLPendingExprRows
  AguaLPendingChildRead AguaLPendingChildScope AguaLPendingChildLevelSites
  AguaLArenaMemory AguaLPendingStackWriters AguaLPendingStackSafe AguaLPendingStackPush AguaLPendingStackFrame
  AguaLPendingChildArrayData AguaLPendingChildArrayScope
  AguaCheckerSourcePart023 AguaCheckerSourcePart024 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingChildArrayData AguaLPendingChildArrayScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildArraySites.
Local Notation P := AguaCheckerSourceProgram.
Module R := AguaLPendingExprRows.
Module H := AguaLPendingChildRead.
Module A := AguaLPendingChildArrayScope.
Lemma forall_code : lookup P "infer_forall" = Some AguaCheckerSourceFn0760.
Proof. reflexivity. Qed.
Lemma pis_code : lookup P "infer_pis" = Some AguaCheckerSourceFn0770.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add ld64 ldc exec invoke run set64.

Lemma assign o k x e s (Q B:state -> Prop) :
  AguaLPendingChildScope.Supply o (Assign x e) s ->
  (forall v, evalE e s = Ok v -> Q (setLoc s x v)) ->
  A.Scope o k (Assign x e) s Q B.
Proof.
  intros Before Next. split;[exact Before|]. intros r t Run _. cbn [step] in Run.
  destruct (bind_ok Run) as [v [Read End]]. injection End as Eq Last. subst r t.
  exact (Next _ Read).
Qed.
Lemma guard o k test reason s (Q B:state -> Prop) :
  (evalC test s = Ok false -> Q s) ->
  A.Scope o k (Ite test (Stop (Const reason)) Skip) s Q B.
Proof.
  intros Next [|] Test.
  - split;[exact I|]. intros r t Run. cbn [step evalE bind] in Run. discriminate.
  - split;[exact I|]. intros r t Run _. cbn [step] in Run. injection Run as Eq Last.
    subst r t. exact (Next Test).
Qed.
Lemma dispatch o k xs f args s (Q B:state -> Prop) :
  (forall vs, evalArgs args s = Ok vs -> Entry f (State (heap s) (localsInit vs))) ->
  (forall vs t, Post (heap s) t -> Q (setLocs (State t (locals s)) xs vs)) ->
  A.Scope o k (Call xs f args) s Q B.
Proof.
  intros Entry Next. split;[exact Entry|]. intros r t Run After.
  cbn [step] in Run. destruct (bind_ok Run) as [values [Args Rest]].
  destruct (bind_ok Rest) as [[vs mid] [Call Done]]. injection Done as Eq Last. subst r t.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Back. rewrite setLocs_heap in After.
  destruct mid as [mem locs]. cbn [locals] in Back. subst locs. exact (Next vs mem After).
Qed.

Lemma call o k xs f args s (Q B:state -> Prop) :
  pass f = true -> AguaLPendingStackWriters.ordinaryCall f || leaf f = true ->
  (forall vs t, Post (heap s) t -> Stk.Frame (heap s) t ->
    Q (setLocs (State t (locals s)) xs vs)) ->
  A.Scope o k (Call xs f args) s Q B.
Proof.
  intros Clear Name Next. split;[intros vs _;exact (A.untouched _ _ _ Clear)|].
  intros r t Run After.
  cbn [step] in Run. destruct (bind_ok Run) as [values [Args Rest]].
  destruct (bind_ok Rest) as [[vs mid] [Call Done]]. injection Done as Eq Last. subst r t.
  pose proof (AguaLPendingStackFrame.calls k _ _ _ _ _ Name Call) as Same.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Back. rewrite setLocs_heap in After.
  destruct mid as [mem locs]. cbn [locals] in Back. subst locs. exact (Next vs mem After Same).
Qed.
Lemma other o k i e s (Q B:state -> Prop) :
  (forall t, Post (heap s) t -> Stk.Frame (heap s) t -> Q (State t (locals s))) ->
  A.Scope o k (St64 144 i e) s Q B.
Proof.
  intros Next. split;[exact I|]. intros r t Run After.
  cbn [step] in Run. destruct (bind_ok Run) as [j [_ Rest]].
  destruct (bind_ok Rest) as [v [_ Done]].
  destruct (bound j (words (heap s) (tier0 144)));[|discriminate].
  injection Done as Eq Last. subst r t. exact (Next _ After (Psh.first _ _ _)).
Qed.
Lemma push o k i e s (Q B:state -> Prop) j v :
  evalE i s = Ok j -> evalE e s = Ok v ->
  H.Good (heap s) -> Readable (heap s) v ->
  (forall t, Post (heap s) t -> Cell t j ->
    (j = Stk.top (heap s) -> Stk.Frame (heap s) t) -> Q (State t (locals s))) ->
  A.Scope o k (St64 145 i e) s Q B.
Proof.
  intros Index Value Good Read Next. split;[exact I|].
  intros r t Run After. cbn [step] in Run. rewrite Index in Run. cbn [bind] in Run.
  rewrite Value in Run. cbn [bind] in Run.
  destruct (bound j (words (heap s) (tier0 145))) eqn:Inside;[|discriminate].
  injection Run as Eq Last. subst r t.
  exact (Next _ After (inserted _ _ _ Good After Read Inside) (Psh.push _ _ _)).
Qed.
Lemma counter o k e s (Q B:state -> Prop) :
  (forall t, Post (heap s) t -> words t (tier0 145) = words (heap s) (tier0 145) ->
    Q (State t (locals s))) ->
  A.Scope o k (St64 1 (Const (W 136)) e) s Q B.
Proof.
  intros Next. split;[exact I|]. intros r t Run After.
  cbn [step] in Run. destruct (bind_ok Run) as [j [_ Rest]].
  destruct (bind_ok Rest) as [v [_ Done]].
  destruct (bound j (words (heap s) (tier0 1)));[|discriminate].
  injection Done as Eq Last. subst r t.
  exact (Next _ After (AguaLPendingStackWriters.away (heap s) (tier0 1) j v ltac:(discriminate))).
Qed.
Lemma commit o k e s (Q B:state -> Prop) v :
  evalE e s = Ok v ->
  (forall t, Post (heap s) t -> words t (tier0 145) = words (heap s) (tier0 145) ->
    Stk.top t = v -> Q (State t (locals s))) ->
  A.Scope o k (St64 1 (Const (W 137)) e) s Q B.
Proof.
  intros Index Next. split;[exact I|]. intros r t Run After.
  cbn [step] in Run. destruct (bind_ok Run) as [j [Key Rest]].
  change (Ok (W 137) = Ok j) in Key. injection Key as Eq. subst j.
  rewrite Index in Rest. cbn [bind] in Rest.
  destruct (bound (W 137) (words (heap s) (tier0 1))) eqn:Inside;[|discriminate].
  injection Rest as Eq Last. subst r t.
  refine (Next (set64 (heap s) (tier0 1) (W 137) v) After _ _).
  - apply AguaLPendingStackWriters.away. discriminate.
  - unfold Stk.top. rewrite AguaLArenaMemory.read_word_set64,X64Words.eqb_refl,Inside. reflexivity.
Qed.

Local Ltac sequence :=
  lazymatch goal with
  | |- A.Scope ?o ?k (Seq ?a ?b) ?s ?q ?br =>
    change (A.Scope o k a s (fun u => A.Scope o k b u q br) br)
  end.
Local Ltac do_call := sequence;apply call;[reflexivity|reflexivity|cbv beta].
Local Ltac do_guard := sequence;apply guard;cbv beta.
Local Ltac do_assign := sequence;apply assign;[intros Eq;discriminate Eq|cbv beta].
Lemma initial k s : A.Scope "infer_forall" k (body AguaCheckerSourceFn0760) s Any Any.
Proof.
  cbn [body AguaCheckerSourceFn0760].
  do_guard. intros _. do_call. intros firstReply initialHeap _ _. do_call. intros vs m After _.
  do_guard. intros _. do_assign. intros u Tier.
  change (Ok (R.Tier (hd (W 0) vs)) = Ok u) in Tier. injection Tier as T. subst u.
  do_assign. intros i _. do_guard. intros Open. do_guard. intros Count.
  do_assign. intros x Load.
  pose proof (R.row m (hd (W 0) vs) i x Open Count Load) as Row.
  pose proof (proj1 (proj1 (proj1 After)) _ _ _ Row) as First.
  do_call. intros ? a Fvar _.
  do_assign. intros ? _. do_assign. intros base _.
  do_guard. intros _. do_guard. intros Test.
  change (Ok (U (len64 a (tier0 145)) <=? U base) = Ok false) in Test.
  injection Test as Small. pose proof (Psh.room _ _ Small) as Large.
  sequence. apply other. cbv beta. intros b Store _.
  pose proof (H.preserve m b x (proj1 (proj1 After))
    (H.chain m a b (proj1 Fvar) (proj1 Store)) First) as Read.
  sequence. apply push with (j:=base) (v:=x);
    [reflexivity|reflexivity|exact (proj1 (proj1 Store))|exact Read|].
  cbv beta. intros c Inserted New _.
  sequence. apply counter. cbv beta. intros d Next Same.
  sequence. apply commit with (v:=add base (W 1));[reflexivity|].
  cbv beta. intros t Last More Top.
  rewrite <- Psh.one in Large.
  pose proof (publish c t base (W 1) (chain c d t Next Last)
    (eq_trans More Same) Top Large (one _ _ New)) as Range.
  sequence. apply dispatch.
  - intros args Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Values. subst args.
    split;[intros _;exact Range|discriminate].
  - cbv beta. intros ? ? _. apply A.free;[discriminate|reflexivity|intros;exact I|intros;exact I].
Qed.

Definition Counted s := Range (heap s) (locals s 7) (locals s 5).
Lemma growing k s : Counted s -> A.Scope "infer_pis" k (body AguaCheckerSourceFn0770) s Any Any.
Proof.
  intro Begin. cbn [body AguaCheckerSourceFn0770]. sequence.
  exists Counted. split;[exact Begin|]. intros j u Start. split.
  - intros _. do_assign. intros ? _. do_assign. intros ? _.
    do_guard. intros _. do_guard. intros _.
    do_assign. intros ? _. do_assign. intros ? _.
    do_call. intros instReplies m1 Inst S1. do_call. intros inferReplies m2 Infer S2. do_call. intros vs m Whnf S3.
    do_guard. intros _. do_assign. intros tier Tier.
    change (Ok (R.Tier (hd (W 0) vs)) = Ok tier) in Tier. injection Tier as T. subst tier.
    do_assign. intros i _. do_guard. intros Open. do_guard. intros Count.
    do_assign. intros x Load.
    pose proof (R.row m (hd (W 0) vs) i x Open Count Load) as Row.
    pose proof (proj1 (proj1 (proj1 Whnf)) _ _ _ Row) as First.
    do_call. intros ? a Fvar S4. do_guard. intros _. do_guard. intros Test.
    change (Ok (U (len64 a (tier0 145)) <=? U (add (locals u 7) (locals u 5))) = Ok false) in Test.
    injection Test as Small. pose proof (Psh.room _ _ Small) as Large.
    sequence. apply other. cbv beta. intros b Store S5.
    pose proof (H.preserve m b x (proj1 (proj1 Whnf))
      (H.chain m a b (proj1 Fvar) (proj1 Store)) First) as Read.
    sequence. apply push with (j:=add (locals u 7) (locals u 5)) (v:=x);
      [reflexivity|reflexivity|exact (proj1 (proj1 Store))|exact Read|].
    cbv beta. intros c Inserted New Move.
    pose proof (chain (heap u) m2 c (chain (heap u) m1 m2 Inst Infer)
      (chain m2 m c Whnf (chain m a c Fvar (chain a b c Store Inserted)))) as Retain.
    pose proof (Stk.chain (heap u) m2 b (Stk.chain (heap u) m1 m2 S1 S2)
      (Stk.chain m2 m b S3 (Stk.chain m a b S4 S5))) as Saved.
    assert (At : add (locals u 7) (locals u 5) = Stk.top b).
    { rewrite (proj1 Saved). exact (position _ _ _ Start). }
    pose proof (keep (heap u) c _ _ Retain (Stk.chain _ _ _ Saved (Move At)) Start) as Earlier.
    do_assign. intros n Inc.
    change (Ok (add (locals u 5) (W 1)) = Ok n) in Inc. injection Inc as Eq. subst n.
    sequence. apply counter. cbv beta. intros d Next Same.
    sequence. apply commit with (v:=add (locals u 7) (add (locals u 5) (W 1)));[reflexivity|].
    cbv beta. intros t Last More Top.
    do_assign. intros ? _. apply assign;[intros Eq;discriminate Eq|].
    intros ? _. exact (AguaLPendingChildArrayData.extend c t _ _ (chain c d t Next Last)
      (eq_trans More Same) Top Earlier New Large).
  - intros _. cbv beta. sequence. apply dispatch.
    + intros args Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Values. subst args.
      split;[discriminate|intros _;exact Start].
    + cbv beta. intros ? ? _. apply A.free;[discriminate|reflexivity|intros;exact I|intros;exact I].
Qed.

Lemma leaf k s : Range (heap s) (locals s 6) (locals s 4) ->
  A.Scope "infer_pis_leaf" k (body AguaCheckerSourceFn0771) s Any Any.
Proof.
  intro Start. cbn [body AguaCheckerSourceFn0771].
  do_call. intros ? a Inst S1. do_call. intros ? b Infer S2. do_call. intros ? t Ensure S3.
  pose proof (keep _ t _ _ (chain (heap s) a t Inst (chain a b t Infer Ensure))
    (Stk.chain (heap s) a t S1 (Stk.chain a b t S2 S3)) Start) as Prefix.
  sequence. apply assign.
  - intros _ _. apply domain. exact Prefix.
  - cbv beta. intros ? _. sequence. exists Any. split;[exact I|]. intros j u _. split.
    + intros _. sequence. apply assign;[intros _ Eq;discriminate Eq|].
      cbv beta. intros ? _. apply call;[reflexivity|reflexivity|intros;exact I].
    + intros _. cbv beta. do_call. intros ? ? _ _. split;[exact I|].
      intros flag mid _ _. destruct flag;exact I.
Qed.

Lemma enter f n fd s :
  ordinary f = true -> lookup P f = Some fd -> Entry f s ->
  A.At f n (body fd) s Any Any.
Proof.
  intros Ordinary Find Entry. destruct n as [|k];[exact I|].
  destruct (String.eqb f "infer_forall") eqn:Forall.
  { apply String.eqb_eq in Forall. subst f. rewrite forall_code in Find.
    injection Find as Eq. subst fd. exact (initial k s). }
  destruct (String.eqb f "infer_pis") eqn:Pis.
  { apply String.eqb_eq in Pis. subst f. rewrite pis_code in Find.
    injection Find as Eq. subst fd. exact (growing k s (proj1 Entry eq_refl)). }
  destruct (String.eqb f "infer_pis_leaf") eqn:Leaf.
  { apply String.eqb_eq in Leaf. subst f. rewrite AguaLPendingChildLevelSites.pis_code in Find.
    injection Find as Eq. subst fd. exact (leaf k s (proj2 Entry eq_refl)). }
  pose proof (A.closed _ A.checked _ _ Find Ordinary) as Quiet.
  unfold special,pass in Quiet. rewrite Forall,Pis,Leaf in Quiet.
  apply String.eqb_neq in Leaf. exact (A.free _ _ _ _ Any Any Leaf Quiet (fun _ => I) (fun _ => I)).
Qed.
End AguaLPendingChildArraySites.
Print Assumptions AguaLPendingChildArraySites.enter.
