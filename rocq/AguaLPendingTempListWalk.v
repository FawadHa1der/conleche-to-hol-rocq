(** Each level walker checks the 32-bit guard immediately before
    writing array 144. Recursive calls only write more checked values,
    so an earlier narrow cell remains narrow even without a separate
    no-alias argument for the destination. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLProtectedArray AguaLPendingBlockPrepare AguaLPendingBasisWidth
  AguaLPendingPinReadLevel AguaLPendingExprRows AguaLPendingParamSlpSites
  AguaLPendingTempSubPath AguaLPendingTempSliceCalls AguaLPendingTempIntern
  AguaLPendingTempListCopy AguaLPendingTempHandles AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLProtectedArray AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListWalk.
Local Notation P := AguaCheckerSourceProgram.
Definition helpers f := AguaLPendingTempSliceCalls.allowed f && negb (String.eqb f "ek_copy") &&
  negb (String.eqb f "keys_push").
Lemma closed : ArrayClosed 144 helpers P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Definition Cell m i := Low (readWord m (tier0 144) i).
Definition Filled t dst n := forall j, 0 <= j < U n -> Cell t (add dst (W j)).
Definition Keep m t := forall i, Cell m i -> Cell t i.
Definition Result s t :=
  Keep (heap s) (heap t) /\ Filled (heap t) (locals s 2) (locals s 1).
Definition Read f k := forall vs s replies t,
  invoke P (exec P k) f vs s = Ok (replies,t) ->
  Result (State (heap s) (localsInit vs)) t.
Definition Good k c := forall s r t, step P (exec P k) c s = Ok (r,t) ->
  X64Words.eqb (locals s 1) (W 0) = false -> Result s t.
Definition test := Compare Eq (Var 1) (Const (W 0)).
Definition recursive := [Binary BAdd (Var 0) (Const (W 1));Binary BSub (Var 1) (Const (W 1));
  Binary BAdd (Var 2) (Const (W 1));Var 3;Var 4;Var 5;Var 6].
Definition suffix f x y :=
  Seq (Ite (Compare Ule (Const (W 4294967296)) (Var x)) (Stop (Const (W 0))) Skip)
  (Seq (St64 144 (Var 2) (Var x)) (Seq (Call [y] f recursive) (Return [Var y]))).
Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64 set64 X64Words.eqb.
Lemma narrow m dst n : Filled m dst n -> AguaLPendingTempListCopy.Span m dst n.
Proof.
  intros All j x Inside Read. rewrite <- (front_id_ld64 _ _ _ _ Read). exact (All _ Inside).
Qed.
Lemma prepend m t dst n x : Low x -> bound dst (words m (tier0 144)) = true ->
  X64Words.eqb n (W 0) = false ->
  Keep (set64 m (tier0 144) dst x) t -> Filled t (add dst (W 1)) (sub n (W 1)) ->
  Keep m t /\ Filled t dst n.
Proof.
  intros Small Slot More Later Tail. split.
  - intros i Before. apply Later. unfold Cell. rewrite read_word_set64,tier_eq_refl,Slot.
    destruct (X64Words.eqb dst i);[exact Small|exact Before].
  - intros j Inside. destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero. apply Later. unfold Cell.
      rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl,Slot. exact Small.
    + pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
      pose proof (Tail (j-1) ltac:(lia)) as Narrow. rewrite add_assoc,add_word_constants in Narrow.
      replace (1 + (j-1)) with j in Narrow by lia. exact Narrow.
Qed.
Lemma write f k x y : Read f k -> Good k (suffix f x y).
Proof.
  intros IH s r t Run More. unfold suffix in Run.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Run) as [Bound Rest].
  change (Ok (U (W 4294967296) <=? U (locals s x)) = Ok false) in Bound.
  injection Bound as Narrow. rewrite AguaLPendingTempIntern.limit in Narrow.
  cbn [step evalE bind] in Rest.
  destruct (bound (locals s 2) (words (heap s) (tier0 144))) eqn:Slot;
    cbn [bind] in Rest;[|discriminate].
  set (mid := setHeap s (set64 (heap s) (tier0 144) (locals s 2) (locals s x))) in Rest.
  destruct (bind_ok Rest) as [[flag next] [First Last]].
  destruct (bind_ok First) as [vs [Eval After]].
  destruct (bind_ok After) as [[out u] [Call Done]].
  injection Done as Signal End. subst flag next.
  cbn [step evalArgs evalE bind] in Last. injection Last as Return LastState. subst t.
  cbn [recursive evalArgs evalE bind locals setHeap] in Eval. injection Eval as Eq. subst vs.
  destruct (IH _ _ _ _ Call) as [KeepAll FilledTail].
  (* A singleton output list only updates the local register. *)
  change (Keep (heap s) (heap u) /\ Filled (heap u) (locals s 2) (locals s 1)).
  exact (prepend (heap s) (heap u) (locals s 2) (locals s 1) (locals s x)
    (proj1 (Z.leb_gt _ _) Narrow) Slot More KeepAll FilledTail).
Qed.
Lemma through k a b : arraySafeb 144 helpers a = true ->
  AguaLPendingBlockPrepare.frame 1 a = true -> AguaLPendingBlockPrepare.frame 2 a = true ->
  Good k b -> Good k (Seq a b).
Proof.
  intros Safe Count Base Tail s r t Run More. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [First Rest]].
  destruct (AguaLPendingBlockPrepare.keeps _ _ _ _ _ _ _ Count First) as [NormalA N].
  pose proof (proj2 (AguaLPendingBlockPrepare.keeps _ _ _ _ _ _ _ Base First)) as D.
  subst flag.
  pose proof (step_array_preserved _ _ _ _ closed (exec_array_preserved _ _ _ k closed)
    a s Normal mid Safe First (tier0 144) eq_refl) as Saved.
  destruct (Tail _ _ _ Rest ltac:(now rewrite N)) as [KeepAll Full].
  split;[|now rewrite D,N in Full]. intros i Small. apply KeepAll.
  unfold Cell,readWord. now rewrite Saved.
Qed.
Lemma start f k fd tail :
  lookup P f = Some fd -> body fd = Seq (Ite test (Return [Const (W 0)]) Skip) tail ->
  Good k tail -> Read f (Datatypes.S k).
Proof.
  intros Code Shape Finish vs s replies t Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code Run) as (r & u & Body & _ & End). subst t.
  rewrite exec_unroll,Shape in Body.
  set (a := State (heap s) (localsInit vs)) in *.
  cbn [step test evalC evalCmp evalE bind evalArgs] in Body.
  destruct (X64Words.eqb (locals a 1) (W 0)) eqn:Zero;cbn [bind evalArgs evalE] in Body.
  - injection Body as Flag Final. subst u. split;[intros i Before;exact Before|].
    intros j Index. apply X64Words.eqb_spec in Zero. rewrite Zero,zero_unsigned in Index. lia.
  - exact (Finish a _ _ Body Zero).
Qed.
Local Transparent invoke exec.
Lemma zero f : Read f O.
Proof. intros vs s replies t Run. unfold invoke in Run. destruct (lookup P f);discriminate. Qed.

Theorem sle k : Read "sle_go" k.
Proof.
  induction k as [|k IH];[apply zero|].
  eapply start;[exact AguaLPendingTempSubPath.sle_code| |].
  - cbn [AguaL.body AguaCheckerSourceFn1520]. reflexivity.
  - apply through;[reflexivity|reflexivity|reflexivity|]. exact (write _ _ 7 8 IH).
Qed.
Theorem sls k : Read "sls_go" k.
Proof.
  induction k as [|k IH];[apply zero|].
  eapply start;[exact AguaLPendingTempSubPath.sls_code| |].
  - cbn [AguaL.body AguaCheckerSourceFn1524]. reflexivity.
  - apply through;[reflexivity|reflexivity|reflexivity|]. exact (write _ _ 7 8 IH).
Qed.
Theorem slp k : Read "slp_go" k.
Proof.
  induction k as [|k IH];[apply zero|].
  eapply start;[exact AguaLPendingParamSlpSites.slp_code| |].
  - cbn [AguaL.body AguaCheckerSourceFn1523]. reflexivity.
  - do 2 (apply through;[reflexivity|reflexivity|reflexivity|]). exact (write _ _ 9 10 IH).
Qed.
End AguaLPendingTempListWalk.
Print Assumptions AguaLPendingTempListWalk.sle.
Print Assumptions AguaLPendingTempListWalk.sls.
Print Assumptions AguaLPendingTempListWalk.slp.
