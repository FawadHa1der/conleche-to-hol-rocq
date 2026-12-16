(** Each iteration of nat_pow returns an offset captured just before
    the last multiplication of the iteration. The fixed positive loop
    count rules out returning the original offset without multiplying. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaPool AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingPoolMul AguaLPendingPoolPow AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceHandoff AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaPool AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingPoolPow AguaLPendingSliceCursor AguaLPendingSliceDirect AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSlicePower.
Local Notation P := AguaCheckerSourceProgram.
Definition multiply f := String.eqb f "nat_mul".
Definition test := Compare Ult (Const (W 0)) (Var 5).
Definition bit := Compare Ne (Binary BAnd (Binary BShr (Var 2) (Var 5)) (Const (W 1))) (Const (W 0)).
Definition factor x y := Call [4%nat] "nat_mul" [Var 3;Var 4;Var x;Var y].
Definition block x y tail :=
  Seq (load 6) (Seq (factor x y) tail).
Definition publish := Assign 3 (Var 6).
Definition square := block 3 4 (Seq publish (Ite bit (product 0 1) Skip)).
Definition decrement := Assign 5 (Binary BSub (Var 5) (Const (W 1))).
Lemma layout : iteration = Seq decrement square.
Proof. reflexivity. Qed.
Lemma positive : (U (W 0) <? U (W 25)) = true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U invoke exec ld64.
Section Invocation.
Variable input : list X64Words.byte.
Variable pins : list X64Words.byte.
Variable Entries : AtEntries input pins multiply.
Local Notation Path := (AguaLPendingSliceTrace.site abiFuelM (AguaLPendingSliceHandoff.loaded input pins) "nat_pow").

Lemma transfer k x y tail s t :
  Path (Datatypes.S k) (block x y tail) s ->
  step P (exec P k) (block x y tail) s = Ok (Normal,t) ->
  exists v, Path (Datatypes.S k) tail v /\ Saved 6 false v /\
    step P (exec P k) tail v = Ok (Normal,t).
Proof.
  intros At Run. unfold block in Run,At. cbn [step] in Run.
  destruct (bind_ok Run) as [[r u] [Read More]].
  assert (N : r = Normal).
  { cbn [step load] in Read. destruct (bind_ok Read) as [w [_ End]].
    injection End as Eq Last. symmetry. exact Eq. }
  subst r. change (step P (exec P k) (Seq (factor x y) tail) u = Ok (Normal,t)) in More. cbn [step] in More.
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ At Read) as Then.
  destruct (bind_ok More) as [[r v] [Visit Rest]].
  assert (N : r = Normal).
  { cbn [step factor] in Visit. destruct (bind_ok Visit) as [values [_ Next]].
    destruct (bind_ok Next) as [[vs mid] [_ Done]]. injection Done as Eq Last.
    symmetry. exact Eq. }
  subst r. exists v. split; [exact (@Second _ _ _ _ _ _ _ _ _ _ Then Visit)|].
  split; [|exact Rest].
  assert (Old : Saved 6 false u).
  { cbn [step factor] in Visit. destruct (bind_ok Visit) as [values [Args Next]].
    pose proof (Entries "nat_mul" _ k values (heap u) eq_refl AguaLPendingPoolMul.code
      (@Descend "check_a" abiFuelM [W 0] (AguaLPendingSliceHandoff.loaded input pins) "nat_pow" k
        [4%nat] "nat_mul" [Var 3;Var 4;Var x;Var y] u values _
        (@First _ _ _ _ _ _ _ _ _ Then) Args AguaLPendingPoolMul.code)) as Cur.
    rewrite (AguaLPendingSliceDirect.loaded k 6 s u Read) in Cur |- *.
    exact Cur. }
  exact (save_local k 6 false (factor x y) u v eq_refl Old Visit).
Qed.
Lemma write k s t :
  Saved 6 false s -> step P (exec P k) publish s = Ok (Normal,t) -> Saved 3 false t.
Proof.
  intros Old Run. cbn [publish step evalE bind] in Run.
  injection Run as Last. subst t. exact Old.
Qed.
Lemma completed k s t :
  Path (Datatypes.S k) iteration s ->
  step P (exec P k) iteration s = Ok (Normal,t) -> Saved 3 false t.
Proof.
  intros At Run. rewrite layout in At,Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[r u] [Dec More]].
  assert (N : r = Normal).
  { cbn [step decrement evalE bind] in Dec. injection Dec as Eq Last. symmetry. exact Eq. }
  subst r.
  destruct (transfer k 3 4 (Seq publish (Ite bit (product 0 1) Skip)) u t
    (@Second _ _ _ _ _ _ _ _ _ _ At Dec) More) as (v & Then & Old & Rest).
  cbn [step] in Rest. destruct (bind_ok Rest) as [[r w] [Pub End]].
  assert (N : r = Normal).
  { cbn [step publish evalE bind] in Pub. injection Pub as IsNormal Eq2. symmetry. exact IsNormal. }
  subst r. pose proof (@Second _ _ _ _ _ _ _ _ _ _ Then Pub) as BranchAt.
  change (step P (exec P k) (Ite bit (product 0 1) Skip) w = Ok (Normal,t)) in End.
  cbn [step] in End. destruct (bind_ok End) as [take [Test Arm]]. destruct take.
  - destruct (transfer k 0 1 publish w t
      (@Branch _ _ _ _ _ _ _ _ _ _ _ BranchAt Test) Arm) as (z & _ & SavedZ & Finish).
    exact (write _ _ _ SavedZ Finish).
  - cbn [step] in Arm. injection Arm as Last. subst t. exact (write _ _ _ Old Pub).
Qed.
Lemma after k s sig t :
  Path k powers s -> exec P k powers s = Ok (sig,t) ->
  (evalC test s = Ok false -> Saved 3 false s) -> sig = Normal /\ Saved 3 false t.
Proof.
  revert s. induction k as [|k IH]; intros s At Run Zero; [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. change (step P (exec P k) (While test iteration) s = Ok (sig,t)) in Run.
  cbn [step] in Run. destruct (bind_ok Run) as [take [Cond More]]. destruct take.
  - cbn [step] in More. destruct (bind_ok More) as [[r mid] [Body Tail]].
    pose proof (proj1 (iteration_keeps k s r mid Body)) as N. subst r.
    change (Path (Datatypes.S k) (While test iteration) s) in At.
    exact (IH mid (@Iterate _ _ _ _ _ _ _ _ _ _ At Cond Body) Tail
      (fun _ => completed k s mid (@LoopBody _ _ _ _ _ _ _ _ _ At Cond) Body)).
  - injection More as N Last. subst sig t. exact (conj eq_refl (Zero Cond)).
Qed.

Lemma finish_low k s sig t :
  Path (Datatypes.S k) finish s ->
  step P (exec P k) finish s = Ok (sig,t) ->
  locals s 5 = W 25 -> Flag (heap t) = W 0 ->
  poolTier (hd (W 0) (retVal sig)) = W 0.
Proof.
  intros At Run N Off. unfold finish in At,Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[r mid] [Loop Tail]].
  assert (Started : evalC test s = Ok false -> Saved 3 false s).
  { cbn [test evalC evalE evalCmp bind]. rewrite N,positive. discriminate. }
  change (step P (exec P k) powers s = Ok (r,mid)) in Loop.
  rewrite <- exec_unroll in Loop.
  destruct (after _ _ _ _ (@First _ _ _ _ _ _ _ _ _ At) Loop Started) as [NormalStep Stored].
  subst r. cbn [step evalArgs evalE bind] in Tail.
  injection Tail as End Last. subst sig t. exact (Stored Off).
Qed.

Definition linear c :=
  match c with
  | Assign _ _ | St64 _ _ _ | St64T _ _ _ _ | Ite _ (Stop _) Skip => true
  | _ => false
  end.
Lemma ordinary k c s sig t :
  linear c = true -> step P (exec P k) c s = Ok (sig,t) -> sig = Normal.
Proof.
  destruct c as [|x e|a i e|a i e|a b|cond a b|cond a|
    |es|ys f args|e|g e|a tier i e|d i src r n|d i src r n|x src i e classes|a tier i e];
    cbn [linear]; try discriminate; intros Good Run; cbn [step] in Run.
  - destruct (bind_ok Run) as [v [_ End]]. injection End as N Last. symmetry. exact N.
  - destruct (bind_ok Run) as [j [_ Next]]. destruct (bind_ok Next) as [v [_ End]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate].
    injection End as N Last. symmetry. exact N.
  - destruct a; try discriminate Good. destruct b; try discriminate Good.
    destruct (evalC cond s) as [[|]|err]; cbn [step bind] in Run; [|injection Run as N Last; symmetry;exact N|discriminate].
    match type of Run with
    | context [evalE ?arg ?state] => destruct (evalE arg state); discriminate
    end.
  - destruct (bind_ok Run) as [u [_ Next]]. destruct (bind_ok Next) as [j [_ More]].
    destruct (bind_ok More) as [v [_ End]].
    destruct (bound j (words (heap s) (tierA a u))); [|discriminate].
    injection End as N Last. symmetry. exact N.
Qed.
Lemma advance k a b s sig t :
  Path (Datatypes.S k) (Seq a b) s -> step P (exec P k) (Seq a b) s = Ok (sig,t) ->
  linear a = true ->
  exists mid, step P (exec P k) a s = Ok (Normal,mid) /\
    Path (Datatypes.S k) b mid /\ step P (exec P k) b mid = Ok (sig,t).
Proof.
  intros At Run Good. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [One Two]].
  pose proof (ordinary _ _ _ _ _ Good One) as NormalStep. subst flag.
  exists mid. exact (conj One (conj (@Second _ _ _ _ _ _ _ _ _ _ At One) Two)).
Qed.
Theorem returned k args s vs t :
  AguaLPendingSliceTrace.site abiFuelM (AguaLPendingSliceHandoff.loaded input pins)
    "nat_pow" k (body AguaCheckerSourceFn1110) (State (heap s) (localsInit args)) ->
  invoke P (exec P k) "nat_pow" args s = Ok (vs,t) ->
  Flag (heap t) = W 0 -> poolTier (hd (W 0) vs) = W 0.
Proof.
  intros At Run Off. destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
    as (sig & last & Body & Values & End). subst vs t.
  destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. rewrite AguaLPendingPoolPow.layout in At,Body.
  unfold initial in At,Body.
  do 7 (
    let mid := fresh "mid" in let PathNext := fresh "PathNext" in let Tail := fresh "Tail" in
    destruct (advance k _ _ _ _ _ At Body eq_refl) as (mid & _ & PathNext & Tail);
    clear At Body; rename PathNext into At; rename Tail into Body).
  destruct (advance _ _ _ _ _ _ At Body eq_refl) as (u & Count & AtFinish & Tail).
  apply (finish_low k u sig last AtFinish Tail); [|exact Off].
  cbn [step evalE bind] in Count. injection Count as Last. subst u. reflexivity.
Qed.
End Invocation.
End AguaLPendingSlicePower.
Print Assumptions AguaLPendingSlicePower.transfer AguaLPendingSlicePower.completed
  AguaLPendingSlicePower.after AguaLPendingSlicePower.returned.
