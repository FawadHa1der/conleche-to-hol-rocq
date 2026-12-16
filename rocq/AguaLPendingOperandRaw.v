(** Prove that every nonempty result of raw_nat_lit comes from a live
    literal record. The CConst branch may return the current cursor,
    but that result always has zero length. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLArenaSchema AguaLArenaSchemas
  AguaLReadOnlyCalls AguaLFrontIdGet AguaLPendingOperandRows
  AguaCheckerSourceProgram AguaLEnvPromoteCv AguaLPendingPersistentCode AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLArenaSchema AguaLArenaSchemas
  AguaLReadOnlyCalls AguaLFrontIdGet AguaLPendingOperandRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOperandRaw.
Local Notation P := AguaCheckerSourceProgram.

Module C := AguaLPendingPersistentCode.
Definition readers f := existsb (String.eqb f) ["raw_nat_lit";"pin_at";"pin_word"].
Lemma checked : readOnlyProgramb readers P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma code : lookup P "raw_nat_lit" = Some AguaCheckerSourceFn1374.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U ld64 ldc X64Words.eqb.

Definition ReadPair m vs := Saved m (hd (W 0) (tl vs)) (hd (W 0) (tl (tl vs))).
Definition Reports m k c s := forall r t,
  step P (exec P k) c s = Ok (r,t) -> ReadPair m (retVal r).
Lemma empty m o : Saved m o (W 0).
Proof. intro Pos. change (0 < 0) in Pos. lia. Qed.

Fixpoint zero c := match c with
  | Seq a b | Ite _ a b => zero a && zero b
  | Return [_;_;Const x] => X64Words.eqb x (W 0)
  | Call _ _ _ | Skip | Stop _ | Assign _ _ => true
  | _ => false
  end.
Lemma zero_step m k c s : zero c = true -> Reports m k c s.
Proof.
  revert s. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros s Zero r t Run; cbn [zero] in Zero; try discriminate Zero; cbn [step] in Run.
  - injection Run as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
  - apply andb_true_iff in Zero as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    destruct flag.
    + exact (IHd mid B r t Rest).
    + injection Rest as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
    + injection Rest as Flag Last. subst r. exact (IHc s A _ _ Prefix).
  - apply andb_true_iff in Zero as [A B]. destruct (bind_ok Run) as [value [_ Chosen]].
    destruct value; [exact (IHc s A r t Chosen)|exact (IHd s B r t Chosen)].
  - destruct es as [|first [|second [|third tail]]]; try discriminate Zero.
    destruct third;destruct tail;try discriminate Zero.
    apply X64Words.eqb_spec in Zero. subst.
    cbn [evalArgs evalE bind] in Run.
    destruct (evalE first s), (evalE second s);cbn [bind] in Run;try discriminate Run.
    injection Run as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
  - destruct (bind_ok Run) as [vs [_ Rest]]. destruct (bind_ok Rest) as [[values mid] [_ Result]].
    injection Result as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
Qed.
Lemma choose m k guard a b s : C.returns a = true ->
  Reports m k a s -> Reports m k b s -> Reports m k (Seq (Ite guard a Skip) b) s.
Proof.
  intros Leaves Yes No r t Run. cbn [step] in Run.
  destruct (evalC guard s) as [[|]|err]; cbn [bind] in Run; [|exact (No r t Run)|discriminate].
  destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
  destruct flag.
  - exact (False_rect _ (C.returns_no_normal _ _ _ _ _ Leaves Prefix)).
  - injection Rest as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
  - injection Rest as Flag Last. subst r. exact (Yes _ _ Prefix).
Qed.
Lemma stop m k guard b s :
  Reports m k b s -> Reports m k (Seq (Ite guard (Stop (Const (W 0))) Skip) b) s.
Proof.
  intros Next r t Run. cbn [step] in Run. destruct (evalC guard s) as [[|]|err];
    cbn [evalE bind] in Run; [discriminate|exact (Next r t Run)|discriminate].
Qed.
Lemma assign m k x e b s :
  (forall v, evalE e s = Ok v -> Reports m k b (setLoc s x v)) ->
  Reports m k (Seq (Assign x e) b) s.
Proof.
  intros Next r t Run. cbn [step] in Run. destruct (evalE e s) as [v|err] eqn:Value; [|discriminate].
  exact (Next v eq_refl r t Run).
Qed.
Lemma mask a : U (evalBin BAnd a (W 1)) < 2.
Proof.
  change (W 1) with (W (Z.ones 1)).
  rewrite (word_and_ones a 1 ltac:(lia) ltac:(change (0<=1<wordModulus); unfold wordModulus; lia)).
  change (U (W (U a mod 2)) < 2).
  rewrite U_W. pose proof (Z.mod_pos_bound (U a) 2 ltac:(lia)).
  rewrite Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Definition lit :=
  Seq (Ite (Compare Ule (Ld64 1 (Binary BAdd (Const (W 2)) (Var 2))) (Var 3))
    (Stop (Const (W 0))) Skip)
    (Seq (Assign 4 (Ld64T 2 (Var 2) (Binary BMul (Var 3) (Const (W 4)))))
      (Seq (Ite (Compare Eq (Var 4) (Const (W 0)))
        (Return [Const (W 1);
          Ld64T 2 (Var 2) (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 1)));
          Ld64T 2 (Var 2) (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 2)))]) Skip)
        (Return [Const (W 0);Const (W 0);Const (W 0)]))).
Local Ltac reduce H :=
  cbn [lit step evalC evalE evalArgs evalCmp bind setLoc heap locals Nat.eqb] in H.
Lemma live k s : U (locals s 2) < 2 -> Reports (heap s) k lit s.
Proof.
  intros Small r t Run. reduce Run.
  destruct (ld64 (heap s) (tier0 1) (evalBin BAdd (W 2) (locals s 2))) as [n|err] eqn:Count;
    reduce Run;[|discriminate].
  destruct (U n <=? U (locals s 3))%Z eqn:Live;reduce Run;[discriminate|].
  apply Z.leb_gt in Live.
  destruct (ld64 (heap s) (tierA 2 (locals s 2)) (evalBin BMul (locals s 3) (W 4))) as [tag|err];
    reduce Run;[|discriminate].
  destruct (X64Words.eqb tag (W 0));reduce Run.
  - destruct (ld64 (heap s) (tierA 2 (locals s 2)) (evalBin BAdd (evalBin BMul (locals s 3) (W 4)) (W 1)))
      as [o|err] eqn:Off;reduce Run;[|discriminate].
    destruct (ld64 (heap s) (tierA 2 (locals s 2)) (evalBin BAdd (evalBin BMul (locals s 3) (W 4)) (W 2)))
      as [len|err] eqn:Len;reduce Run;[|discriminate].
    injection Run as Flag Last. subst r.
    intros Positive. exists (locals s 2),(locals s 3). split; [exact Small|]. split.
    + pose proof (front_id_ld64 _ _ _ _ Count) as Eq.
      change (count (constructorSchema CLit) (heap s) (locals s 2) = n) in Eq. now rewrite Eq.
    + split; [exact (front_id_ld64 _ _ _ _ Off)|exact (front_id_ld64 _ _ _ _ Len)].
  - injection Run as Flag Last. subst r. unfold ReadPair;cbn [retVal hd tl];apply empty.
Qed.

Lemma body_reports k m x : Reports m k (body AguaCheckerSourceFn1374) (State m (localsInit [x])).
Proof.
  cbn [body AguaCheckerSourceFn1374]. apply assign. intros tag _.
  apply assign. intros tier Tier. cbn [evalE bind] in Tier. injection Tier as Same. subst tier.
  apply assign. intros i _. apply stop.
  do 8 (apply choose;[reflexivity|apply zero_step;reflexivity|]).
  apply choose; [reflexivity| |apply zero_step;reflexivity].
  match goal with
  | |- Reports _ _ _ ?s => exact (live k s (mask (evalBin BShr x (W 31))))
  end.
Qed.
Theorem raw k x m vs t :
  run P k "raw_nat_lit" [x] m = Ok (vs,t) -> t = m /\ ReadPair m vs.
Proof.
  intro Run. pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call. split.
  - pose proof (read_only_call readers P k "raw_nat_lit" [x] _ _ _
      (read_only_program_closed _ _ checked) eq_refl Call) as Same.
    injection Same as Final. exact Final.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ code Call) as (r & u & Body & Values & Last).
    subst vs. destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
    rewrite exec_unroll in Body.
    exact (body_reports k m x r u Body).
Qed.
End AguaLPendingOperandRaw.
