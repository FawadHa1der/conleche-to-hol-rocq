(** Actual sort-record loads. The tier, open flag, count and field are
    checked in the same heap. No level comparison is needed here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLReadOnlyCalls AguaLPendingMissScope AguaLPendingWorkerGraphEffects AguaCheckerSourceData
  AguaCheckerSourcePart013 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLReadOnlyCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingExprRows.
Local Notation P := AguaCheckerSourceProgram.

Definition Row (m:mem) (u i x:word) :=
  U u < 2 /\ (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0) /\
  U i < U (readWord m (tier0 1) (add (W 16) u)) /\
  ld64 m (tierA 16 u) i = Ok x.
Definition Sorts (m:mem) := forall u i x, Row m u i x ->
  AguaLPendingWorkerGraphEffects.Readable m x.
Definition Tag h := ldc AguaCheckerSourceData0000
  (evalBin BAnd (evalBin BShr h (W 26)) (W 31)) = Ok (W 2).
Definition Tier h := evalBin BAnd (evalBin BShr h (W 31)) (W 1).
Definition Index h := evalBin BAnd h (W 1140850687).
Definition Closed j := CAnd (Compare Ne (Var j) (Const (W 0)))
  (Compare Eq (Ld64 1 (Const (W 1))) (Const (W 0))).
Definition Outside j l := Compare Ule
  (Ld64 1 (Binary BAdd (Const (W 16)) (Var j))) (Var l).
Lemma code : lookup P "e_view" = Some AguaCheckerSourceFn0446.
Proof. reflexivity. Qed.
Lemma tag0 : X64Words.eqb (W 2) (W 0) = false.
Proof. reflexivity. Qed.
Lemma tag1 : X64Words.eqb (W 2) (W 1) = false.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add ld64 ldc run exec invoke X64Words.eqb.
Lemma small h : U (Tier h) < 2.
Proof.
  unfold Tier. change (W 1) with (W (Z.ones 1)).
  rewrite word_and_ones by (try unfold wordModulus;cbn;lia).
  change (U (W (U (evalBin BShr h (W 31)) mod 2)) < 2).
  pose proof (Z.mod_pos_bound (U (evalBin BShr h (W 31))) 2 ltac:(lia)).
  rewrite word_constant_value by (unfold wordModulus;lia). lia.
Qed.
Lemma active m u :
  evalC (Closed 0) (State m (localsInit [u])) = Ok false ->
  u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0.
Proof.
  cbn [Closed evalC evalCmp evalE bind locals localsInit nth heap].
  destruct (X64Words.eqb u (W 0)) eqn:Zero.
  - intros _. left. exact (proj1 (X64Words.eqb_spec _ _) Zero).
  - cbn [negb bind]. destruct (ld64 m (tier0 1) (W 1)) as [v|err] eqn:Flag;
      cbn [bind];[|discriminate].
    intros Off. right. rewrite (front_id_ld64 _ _ _ _ Flag).
    apply X64Words.eqb_false. now injection Off.
Qed.
Lemma row m h i x :
  evalC (Closed 0) (State m (localsInit [Tier h])) = Ok false ->
  evalC (Outside 0 1) (State m (localsInit [Tier h;i])) = Ok false ->
  ld64 m (tierA 16 (Tier h)) i = Ok x -> Row m (Tier h) i x.
Proof.
  intros Open Count Read. split;[exact (small h)|].
  split;[exact (active _ _ Open)|]. split;[|exact Read].
  cbn [Outside evalC evalCmp evalE evalBin bind locals localsInit nth heap] in Count.
  destruct (ld64 m (tier0 1) (add (W 16) (Tier h))) as [n|err] eqn:Size;
    cbn [bind] in Count; [|discriminate].
  injection Count as Bound. rewrite (front_id_ld64 _ _ _ _ Size).
  exact (proj1 (Z.leb_gt _ _) Bound).
Qed.

Definition readers f := String.eqb f "e_view".
Lemma readonly : ReadOnlyClosed readers P.
Proof.
  intros name fd Same Found. unfold readers in Same. apply String.eqb_eq in Same.
  subst name. rewrite code in Found. injection Found as E. subst fd. reflexivity.
Qed.
Lemma unchanged k m h vs t :
  run P k "e_view" [h] m = Ok (vs,t) -> t = m.
Proof.
  intro Run. pose proof (read_only_call readers P k "e_view" [h]
    (State m (localsInit [])) vs (State t (localsInit []))
    readonly eq_refl (from_run _ _ _ _ _ _ Run)) as Eq. now injection Eq.
Qed.

(** A successful non-sort return has a different first field. This
    structural check avoids expanding the unrelated payload readers. *)
Fixpoint other c := match c with
  | Seq a b | Ite _ a b => other a && other b
  | Return (Const tag :: _) => negb (X64Words.eqb tag (W 2))
  | Skip | Assign _ _ | Stop _ => true
  | _ => false
  end.
Lemma excluded k c s r t :
  step P (exec P k) c s = Ok (r,t) -> other c = true ->
  hd (W 0) (retVal r) <> W 2.
Proof.
  revert s r t. induction c as
    [|x e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IH| |es|xs f args
    |e|g e|a u i e|dest di source si n|dest di source si n|x source i e classes|a u i e];
    intros s r t Run Good; cbn [other] in Good; try discriminate Good; cbn [step] in Run.
  - injection Run as Eq End. subst r. intro Same.
    apply (proj1 (X64Words.eqb_false _ _) tag0). symmetry. exact Same.
  - destruct (bind_ok Run) as [v [_ End]]. injection End as Eq Last. subst r. intro Same.
    apply (proj1 (X64Words.eqb_false _ _) tag0). symmetry. exact Same.
  - apply andb_true_iff in Good as [A B].
    destruct (bind_ok Run) as [[flag mid] [First Rest]]. destruct flag.
    + exact (IHb _ _ _ Rest B).
    + injection Rest as Eq End. subst r. exact (IHa _ _ _ First A).
    + injection Rest as Eq End. subst r. exact (IHa _ _ _ First A).
  - apply andb_true_iff in Good as [A B]. destruct (bind_ok Run) as [v [_ Rest]].
    destruct v;[exact (IHa _ _ _ Rest A)|exact (IHb _ _ _ Rest B)].
  - destruct es as [|e es];[discriminate|]. destruct e;try discriminate Good.
    cbn [evalArgs evalE bind] in Run.
    destruct (evalArgs es s);cbn [bind] in Run;[|discriminate].
    injection Run as Eq End. subst r. apply negb_true_iff in Good.
    exact (proj1 (X64Words.eqb_false _ _) Good).
  - destruct (bind_ok Run) as [v [_ End]]. discriminate End.
Qed.

Lemma assign k j e tail s r t :
  step P (exec P k) (Seq (Assign j e) tail) s = Ok (r,t) ->
  exists v, evalE e s = Ok v /\ step P (exec P k) tail (setLoc s j v) = Ok (r,t).
Proof.
  intro Run. cbn [step] in Run. destruct (evalE e s) as [v|err] eqn:Value;
    cbn [bind] in Run;[|discriminate]. exists v. auto.
Qed.
Lemma guard k test tail s r t :
  step P (exec P k) (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s = Ok (r,t) ->
  evalC test s = Ok false /\ step P (exec P k) tail s = Ok (r,t).
Proof.
  intro Run. cbn [step evalE] in Run.
  destruct (evalC test s) as [[|]|err]; cbn [bind] in Run; try discriminate. auto.
Qed.
Lemma choose k test yes tail s r t :
  step P (exec P k) (Seq (Ite test yes Skip) tail) s = Ok (r,t) ->
  AguaLPendingMissScope.exits yes = true ->
  (evalC test s = Ok true /\ step P (exec P k) yes s = Ok (r,t)) \/
  (evalC test s = Ok false /\ step P (exec P k) tail s = Ok (r,t)).
Proof.
  intros Run Out. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err]; cbn [bind] in Run; [|now right|discriminate].
  left. split;[reflexivity|].
  destruct (step P (exec P k) yes s) as [[flag mid]|err] eqn:Chosen;
    cbn [bind] in Run;[|discriminate].
  destruct flag;[exact (False_rect _ (AguaLPendingMissScope.no_normal _ _ _ _ Out Chosen))|exact Run|exact Run].
Qed.
Lemma sort_case k s r t :
  step P (exec P k)
    (Seq (Ite (Outside 2 3) (Stop (Const (W 0))) Skip)
      (Return [Const (W 2);Ld64T 16 (Var 2) (Var 3);Const (W 0);Const (W 0)])) s = Ok (r,t) ->
  evalC (Outside 2 3) s = Ok false /\
  ld64 (heap s) (tierA 16 (locals s 2)) (locals s 3) = Ok (hd (W 0) (tl (retVal r))).
Proof.
  intro Run. destruct (guard _ _ _ _ _ _ Run) as [Count Rest]. split; [exact Count|].
  cbn [step evalArgs evalE bind] in Rest.
  destruct (ld64 (heap s) (tierA 16 (locals s 2)) (locals s 3)) as [v|err];
    cbn [bind] in Rest;[|discriminate]. injection Rest as Eq End. subst r. reflexivity.
Qed.

Local Ltac skip_other H RightTag Returned :=
  let Test := fresh "Test" in let Other := fresh "Other" in
  let Rest := fresh "Rest" in
  destruct (choose _ _ _ _ _ _ _ H eq_refl) as [[Test Other]|[_ Rest]];
  [exfalso;destruct RightTag as [TagEq|Head];
    [rewrite TagEq in Test;
     cbn [evalC evalE evalCmp bind setLoc locals Nat.eqb] in Test;
     first [rewrite tag0 in Test|rewrite tag1 in Test];discriminate
    |apply (excluded _ _ _ _ _ Other ltac:(vm_compute;reflexivity));rewrite <- Returned;exact Head]
  |clear H;rename Rest into H].

Lemma field k m h vs t :
  (Tag h \/ hd (W 0) vs = W 2) -> run P k "e_view" [h] m = Ok (vs,t) ->
  t = m /\ exists u i, Row m u i (hd (W 0) (tl vs)).
Proof.
  intros Reason Run. split;[exact (unchanged _ _ _ _ _ Run)|].
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & _).
  destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0446] in Body.
  destruct (assign _ _ _ _ _ _ _ Body) as (tag & TagRead & A).
  change (ldc AguaCheckerSourceData0000
    (evalBin BAnd (evalBin BShr h (W 26)) (W 31)) = Ok tag) in TagRead.
  assert (Right : tag = W 2 \/ hd (W 0) vs = W 2).
  { destruct Reason as [Good|Good];[left|now right]. unfold Tag in Good.
    rewrite Good in TagRead. injection TagRead as Eq. symmetry. exact Eq. }
  destruct (assign _ _ _ _ _ _ _ A) as (u & U0 & B).
  change (Ok (Tier h) = Ok u) in U0. injection U0 as Eq. subst u.
  destruct (assign _ _ _ _ _ _ _ B) as (i & I0 & C).
  change (Ok (Index h) = Ok i) in I0. injection I0 as Eq. subst i.
  destruct (guard _ _ _ _ _ _ C) as [_ D].
  destruct (guard _ _ _ _ _ _ D) as [Open E].
  skip_other E Right Values. skip_other E Right Values.
  destruct (choose _ _ _ _ _ _ _ E eq_refl) as [[_ Yes]|[Test Other]].
  - destruct (sort_case _ _ _ _ Yes) as [Count Read].
    rewrite Values. exists (Tier h),(Index h). exact (row m h (Index h) _ Open Count Read).
  - exfalso. destruct Right as [Eq|Head].
    + rewrite Eq in Test. cbn [evalC evalE evalCmp bind setLoc locals Nat.eqb] in Test.
      rewrite X64Words.eqb_refl in Test. discriminate.
    + apply (excluded _ _ _ _ _ Other ltac:(vm_compute;reflexivity)). rewrite <- Values. exact Head.
Qed.

Lemma view k m h vs t :
  Tag h -> run P k "e_view" [h] m = Ok (vs,t) ->
  t = m /\ exists u i, Row m u i (hd (W 0) (tl vs)).
Proof. intros T Run. exact (field _ _ _ _ _ (or_introl T) Run). Qed.
Lemma viewed k m h vs t :
  hd (W 0) vs = W 2 -> run P k "e_view" [h] m = Ok (vs,t) ->
  t = m /\ exists u i, Row m u i (hd (W 0) (tl vs)).
Proof. intros T Run. exact (field _ _ _ _ _ (or_intror T) Run). Qed.
End AguaLPendingExprRows.
Print Assumptions AguaLPendingExprRows.view AguaLPendingExprRows.viewed.
