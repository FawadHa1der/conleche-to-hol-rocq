(** A successful lv_intern may consume a temporary node. Its recursive
    calls and the real two-tier interners return a physically observed,
    recursively denoting handle. No meaning of the input is required.
    Adapted from AguaLPendingRomReadLevel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelStores
  AguaLPendingRomTrees AguaLPendingPinWatch
  AguaCheckerSourceProgram AguaCheckerSourcePart030 AguaLReadOnlyCalls AguaLPendingRomReadLevel AguaLPendingPinReadLevel.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelStores
  AguaLPendingRomTrees AguaLPendingPinWatch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLevelRead.
Local Notation P := AguaCheckerSourceProgram.
Lemma code : lookup P "lv_intern" = Some AguaCheckerSourceFn0982.
Proof. reflexivity. Qed.
Definition nodeReader := String.eqb "lv_node".
Lemma nodeRead : AguaLReadOnlyCalls.readOnlyProgramb nodeReader P = true.
Proof. vm_compute. reflexivity. Qed.
Local Notation after := AguaLPendingPinReadLevel.after.
Local Notation called := AguaLPendingPinReadLevel.called.
Local Notation permit := AguaLPendingPinReadLevel.permit.
Local Notation choose := AguaLPendingRomReadLevel.choose.
Local Notation lift_reply := AguaLPendingRomReadLevel.lift_reply.

Local Opaque AguaCheckerSourceProgram invoke exec U W.
Definition Read k := forall xs s vs t g, Ready g (heap s) ->
  invoke P (exec P k) "lv_intern" xs s = Ok (vs,t) ->
  exists v rest, vs = v :: rest /\ Result g (heap t) v.
Local Notation Reply := AguaLPendingRomReadLevel.Reply.

Lemma first k s args t g : Read k -> Ready g (heap s) ->
  step P (exec P k) (Call [4%nat] "lv_intern" args) s = Ok (Normal,t) ->
  exists next, Ready next (heap t) /\ LevelViewsExtend g next /\ Has next (locals t 4).
Proof.
  intros IH Good Run.
  destruct (called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last).
  destruct (IH _ _ _ _ _ Good Call) as (a & rest & Values & next & Safe & Ext & A).
  subst vs t. exists next. exact (conj Safe (conj Ext A)).
Qed.

Lemma second k s args t g : Read k -> Ready g (heap s) -> Has g (locals s 4) ->
  step P (exec P k) (Call [5%nat] "lv_intern" args) s = Ok (Normal,t) ->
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


Lemma node k outputs args s t :
  step P (exec P k) (Call outputs "lv_node" args) s = Ok (Normal,t) ->
  heap t = heap s.
Proof.
  intro Run. destruct (called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last).
  subst t. rewrite setLocs_heap.
  now rewrite (AguaLReadOnlyCalls.read_only_call nodeReader P k "lv_node" xs s vs u
    (AguaLReadOnlyCalls.read_only_program_closed _ _ nodeRead) eq_refl Call).
Qed.

Lemma finish g k f args test s r t :
  step P (exec P k)
    (Seq (Call [6%nat] f args)
      (Seq (Ite test (Stop (Const (W 0))) Skip) (Return [Var 6]))) s = Ok (r,t) ->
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
  cbn [step evalArgs evalE bind] in EndRun.
  injection EndRun as Signal Last. subst r t. exists h,[]. exact (conj eq_refl Found).
Qed.

Lemma body_read k s r t g :
  Read k -> Ready g (heap s) ->
  step P (exec P k) (body AguaCheckerSourceFn0982) s = Ok (r,t) ->
  Reply g r t.
Proof.
  intros IH Good Run. cbn [body AguaCheckerSourceFn0982] in Run.
  destruct (after _ _ _ _ _ _ _ _ Run) as (u & Head & Rest).
  pose proof (node _ _ _ _ _ Head) as Heap.
  clear Run. rewrite <- Heap in Good.
  refine (choose _ _ _ _ _ _ _ _ Rest _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs] in Args. injection Args as Empty. subst xs.
    exact (proj2 (zero_value g k u vs v Good Call)). }
  intro Tail. refine (choose _ _ _ _ _ _ _ _ Tail _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    exact (proj2 (param_value g k u _ vs v Good Call)). }
  intro ReadA. destruct (after _ _ _ _ _ _ _ _ ReadA) as (x & GetA & TailA).
  destruct (first _ _ _ _ _ IH Good GetA) as (ga & ReadyA & ExtA & A).
  refine (lift_reply _ _ _ _ ExtA _). refine (choose _ _ _ _ _ _ _ _ TailA _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    exact (proj2 (succ_value ga k x _ vs v ReadyA A Call)). }
  intro ReadB. destruct (after _ _ _ _ _ _ _ _ ReadB) as (y & GetB & TailB).
  destruct (second _ _ _ _ _ IH ReadyA A GetB) as (gb & ReadyB & ExtB & A' & B).
  refine (lift_reply _ _ _ _ ExtB _). refine (choose _ _ _ _ _ _ _ _ TailB _ _).
  { intros flag mid Run. refine (finish _ _ _ _ _ _ _ _ Run _).
    intros xs vs v Args Call. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    exact (proj2 (max_value gb k y _ _ vs v ReadyB A' B Call)). }
  intro Test. pose proof (permit _ _ _ _ _ _ Test) as Finish.
  refine (finish _ _ _ _ _ _ _ _ Finish _).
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

End AguaLPendingWorkerLevelRead.
