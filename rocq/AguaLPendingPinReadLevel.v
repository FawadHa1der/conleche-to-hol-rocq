(** Successful calls of rom_level return a handle in an extended level
    graph. The recursive descent is on execution fuel, independent of ROM
    contents. The first child remains visible after reading the second. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelStores
  AguaLPendingPinTrees AguaLPendingPinWatch
  AguaCheckerSourceProgram AguaCheckerSourcePart045.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelStores
  AguaLPendingPinTrees AguaLPendingPinWatch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinReadLevel.
Local Notation P := AguaCheckerSourceProgram.

Lemma code : lookup P "rom_level" = Some AguaCheckerSourceFn1451.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec U W.
Definition Read k := forall xs s vs t g, Ready g (heap s) ->
  invoke P (exec P k) "rom_level" xs s = Ok (vs,t) ->
  exists v rest, vs = v :: rest /\ Result g (heap t) v.
Definition Reply g r t := exists v rest, r = Returned (v :: rest) /\ Result g (heap t) v.

Lemma after k outputs f args tail s r t :
  step P (exec P k) (Seq (Call outputs f args) tail) s = Ok (r,t) ->
  exists mid, step P (exec P k) (Call outputs f args) s = Ok (Normal,mid) /\
    step P (exec P k) tail mid = Ok (r,t).
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [[flag mid] [First Rest]].
  exists mid. destruct (bind_ok First) as [values [_ Call]].
  destruct (bind_ok Call) as [[vs u] [_ Done]]. injection Done as Signal Last.
  subst flag. exact (conj First Rest).
Qed.

Lemma called k outputs f args s t :
  step P (exec P k) (Call outputs f args) s = Ok (Normal,t) ->
  exists xs vs u, evalArgs args s = Ok xs /\ invoke P (exec P k) f xs s = Ok (vs,u) /\
    t = setLocs u outputs vs.
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [xs [Args Rest]].
  destruct (bind_ok Rest) as [[vs u] [Call Done]]. injection Done as Last.
  exists xs,vs,u. exact (conj Args (conj Call (eq_sym Last))).
Qed.

Lemma first k s args t g : Read k -> Ready g (heap s) ->
  step P (exec P k) (Call [4%nat;3%nat] "rom_level" args) s = Ok (Normal,t) ->
  exists next, Ready next (heap t) /\ LevelViewsExtend g next /\ Has next (locals t 4).
Proof.
  intros IH Good Run.
  destruct (called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last).
  destruct (IH _ _ _ _ _ Good Call) as (a & rest & Values & next & Safe & Ext & A).
  subst vs t. exists next. exact (conj Safe (conj Ext A)).
Qed.

Lemma second k s args t g : Read k -> Ready g (heap s) -> Has g (locals s 4) ->
  step P (exec P k) (Call [5%nat;3%nat] "rom_level" args) s = Ok (Normal,t) ->
  exists next, Ready next (heap t) /\ LevelViewsExtend g next /\
    Has next (locals t 4) /\ Has next (locals t 5).
Proof.
  intros IH Good A Run.
  destruct (called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last).
  destruct (IH _ _ _ _ _ Good Call) as (b & rest & Values & next & Safe & Ext & B).
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Back.
  subst vs t. exists next. split; [exact Safe|]. split; [exact Ext|].
  split; [change (Has next (locals u 4)); rewrite Back; exact (extend _ _ _ Ext A)|exact B].
Qed.

Lemma keep_ready m t g : Same m t -> Ready g m -> Ready g t.
Proof. intros Keep [Built Stores]. exact (conj Built (Keep _ Stores)). Qed.

Lemma name k s args t g : Ready g (heap s) ->
  step P (exec P k) (Call [4%nat;3%nat] "rom_name" args) s = Ok (Normal,t) ->
  Ready g (heap t).
Proof.
  intros Good Run.
  destruct (called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last).
  subst t. rewrite setLocs_heap.
  exact (keep_ready _ _ _ (keep k "rom_name" xs s vs u eq_refl Call) Good).
Qed.

Lemma choose g k test a b s r t :
  step P (exec P k) (Seq (Ite test a Skip) b) s = Ok (r,t) ->
  (forall flag u, step P (exec P k) a s = Ok (flag,u) -> Reply g flag u) ->
  (step P (exec P k) b s = Ok (r,t) -> Reply g r t) -> Reply g r t.
Proof.
  intros Run Yes No. cbn [step] in Run. destruct (bind_ok Run) as [[flag u] [Branch Rest]].
  destruct (bind_ok Branch) as [testValue [_ Taken]]. destruct testValue.
  - destruct (Yes _ _ Taken) as (h & vs & Signal & Found).
    subst flag. injection Rest as Signal Last. subst r t.
    exists h,vs. exact (conj eq_refl Found).
  - injection Taken as Signal Last. subst flag u. exact (No Rest).
Qed.

Lemma permit k test tail s r t :
  step P (exec P k) (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s = Ok (r,t) ->
  step P (exec P k) tail s = Ok (r,t).
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [[flag u] [Branch Rest]].
  destruct (bind_ok Branch) as [testValue [_ Taken]]. destruct testValue.
  - destruct (bind_ok Taken) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - injection Taken as Signal Last. subst flag u. exact Rest.
Qed.

Lemma finish g k f args test cursor s r t :
  step P (exec P k)
    (Seq (Call [2%nat] f args)
      (Seq (Ite test (Stop (Const (W 0))) Skip) (Return [Var 2;cursor]))) s = Ok (r,t) ->
  (forall xs vs u, evalArgs args s = Ok xs ->
    invoke P (exec P k) f xs s = Ok (vs,u) ->
    exists h, vs = [h] /\ Result g (heap u) h) ->
  Reply g r t.
Proof.
  intros Run Value.
  destruct (after _ _ _ _ _ _ _ _ Run) as (mid & First & Rest).
  destruct (called _ _ _ _ _ _ First) as (xs & vs & u & Args & Call & Last).
  destruct (Value _ _ _ Args Call) as (h & Values & Found). subst vs mid.
  pose proof (permit _ _ _ _ _ _ Rest) as EndRun.
  cbn [step] in EndRun. destruct (bind_ok EndRun) as [allVals [Eval Done]].
  cbn [evalArgs evalE bind] in Eval. destruct (bind_ok Eval) as [more [_ ReplyVals]].
  injection ReplyVals as Values. subst allVals.
  injection Done as Signal Last. subst r t. exists h,more. exact (conj eq_refl Found).
Qed.

Lemma lift_reply g next r t : LevelViewsExtend g next -> Reply next r t -> Reply g r t.
Proof.
  intros Ext (h & vs & Signal & Found).
  exists h,vs. exact (conj Signal (later _ _ _ _ Ext Found)).
Qed.

Lemma tagged k j e tail s r t :
  step P (exec P k) (Seq (Assign j e) tail) s = Ok (r,t) ->
  exists mid, heap mid = heap s /\ step P (exec P k) tail mid = Ok (r,t).
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [[flag u] [First Rest]].
  destruct (bind_ok First) as [v [_ Done]]. injection Done as Signal Last.
  subst flag u. exists (setLoc s j v). exact (conj eq_refl Rest).
Qed.

Lemma body_read k s r t g :
  Read k -> Ready g (heap s) ->
  step P (exec P k) (body AguaCheckerSourceFn1451) s = Ok (r,t) ->
  Reply g r t.
Proof.
  intros IH Good Run. cbn [body AguaCheckerSourceFn1451] in Run.
  destruct (tagged _ _ _ _ _ _ _ Run) as (u & Heap & Rest).
  clear Run. rewrite <- Heap in Good.
  refine (choose _ _ _ _ _ _ _ _ Rest _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs] in Args. injection Args as Empty. subst xs.
    exact (proj2 (zero_value g k u vs v Good Call)). }
  intro Tail. refine (choose _ _ _ _ _ _ _ _ Tail _ _).
  { intros flag mid Run. destruct (after _ _ _ _ _ _ _ _ Run) as (q & N & Finish).
    pose proof (name _ _ _ _ _ Good N) as ReadyN.
    refine (finish _ _ _ _ _ _ _ _ _ Finish _).
    intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    exact (proj2 (param_value g k q _ vs v ReadyN Call)). }
  intro ReadA. destruct (after _ _ _ _ _ _ _ _ ReadA) as (x & GetA & TailA).
  destruct (first _ _ _ _ _ IH Good GetA) as (ga & ReadyA & ExtA & A).
  refine (lift_reply _ _ _ _ ExtA _). refine (choose _ _ _ _ _ _ _ _ TailA _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    exact (proj2 (succ_value ga k x _ vs v ReadyA A Call)). }
  intro ReadB. destruct (after _ _ _ _ _ _ _ _ ReadB) as (y & GetB & TailB).
  destruct (second _ _ _ _ _ IH ReadyA A GetB) as (gb & ReadyB & ExtB & A' & B).
  refine (lift_reply _ _ _ _ ExtB _). refine (choose _ _ _ _ _ _ _ _ TailB _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    exact (proj2 (max_value gb k y _ _ vs v ReadyB A' B Call)). }
  intro Test. pose proof (permit _ _ _ _ _ _ Test) as Finish.
  refine (finish _ _ _ _ _ _ _ _ _ Finish _).
  intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
  exact (proj2 (imax_value gb k y _ _ vs v ReadyB A' B Call)).
Qed.

Theorem read k : Read k.
Proof.
  induction k as [|k IH]; intros xs s vs t g Good Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
      as (r & u & Body & Values & Last).
  - rewrite exec_zero in Body. discriminate Body.
  - rewrite exec_unroll in Body.
    destruct (body_read k (State (heap s) (localsInit xs)) _ _ g IH Good Body) as (h & rest & Signal & Found).
    subst r vs t. exists h,rest. exact (conj eq_refl Found).
Qed.

Definition KeepsLive m t := Live m -> Live t.
Lemma basic m t : Same m t -> KeepsLive m t.
Proof. intros Keep [g Good]. exists g. exact (keep_ready _ _ _ Keep Good). Qed.
Lemma compose m t u : KeepsLive m t -> KeepsLive t u -> KeepsLive m u.
Proof. intros A B H. exact (B (A H)). Qed.
Lemma level k xs s vs t : true = true ->
  invoke P (exec P k) "rom_level" xs s = Ok (vs,t) -> KeepsLive (heap s) (heap t).
Proof.
  intros _ Run [g Good]. destruct (read _ _ _ _ _ _ Good Run)
    as (v & rest & _ & next & Ready' & _). exists next. exact Ready'.
Qed.

Theorem preserve k c s r t : checkStmt true c = true ->
  step P (exec P k) c s = Ok (r,t) -> Live (heap s) -> Live (heap t).
Proof.
  exact (next true KeepsLive basic compose level k
    (sound true KeepsLive basic compose level k) c s r t).
Qed.
End AguaLPendingPinReadLevel.
Print Assumptions AguaLPendingPinReadLevel.read AguaLPendingPinReadLevel.preserve.
