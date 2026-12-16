(** Propagate the old-row bounds along the actual execution prefix.
    A hidden body can never reach another pool primitive. For the three
    primitives that do nest, the six opening instructions publish one
    limb before their ordinary suffix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolCursor
  AguaLPendingWorkerGraphCode AguaLPendingPoolPow AguaLPendingPoolSucc
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerLimbSites AguaLPendingWorkerUnary
  AguaLPendingHighRows AguaLPendingHighFrame AguaLPendingHighFlow
  AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighPath.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module E := AguaLPendingWorkerPoolEntry.
Module C := AguaLPendingWorkerPoolCursor.
Module H := AguaLPendingWorkerPoolPayload.
Module A := AguaLPendingWorkerUnary.
Module D := AguaLPendingHighFlow.
Module L := AguaLPendingWorkerLimbSites.
Definition stop f :=
  G.hidden f && negb (C.nested f || String.eqb f "nat_add_lit").
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => stop f && negb (G.pool f)
  | _ => true
  end.
Definition check (p : program) := forallb (fun e =>
  negb (stop (fst e)) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true ->
  forall f fd, stop f = true -> lookup p f = Some fd -> quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Good Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as Eq. subst fd.
    rewrite Good in Head. exact Head.
  - exact (IH Tail _ _ Good Find).
Qed.


Lemma intern f : G.interner f = true -> stop f = true.
Proof.
  intro Yes. unfold G.interner in Yes.
  apply existsb_exists in Yes as [g [Names Eq]]. apply String.eqb_eq in Eq. subst f.
  destruct Names as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]]]]]];
    subst g;reflexivity.
Qed.
Lemma halts f : G.pool f = true -> C.nested f = false -> stop f = true.
Proof.
  intros Pool Nested. unfold G.pool in Pool.
  apply existsb_exists in Pool as [g [Member Same]]. apply String.eqb_eq in Same. subst f.
  destruct Member as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]]]]];
    subst g; first [reflexivity | discriminate Nested].
Qed.
Lemma allocated m : Upper m -> High m ->
  bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  bound (W 0) (words (poolStore m (poolTop m) (W 1)) (tier0 1)) = true ->
  H.Bounded m -> H.Bounded (A.initial m).
Proof.
  intros Small Hot Room Slot Before.
  destruct (A.first _ Small Hot Room Slot) as [Now Next].
  refine (AguaLPendingHighRows.carry m (A.initial m) (AguaLPendingHighFrame.one m (W 1)) _ Before).
  rewrite Now,Next. lia.
Qed.

Inductive Prepared : stmt -> state -> Prop :=
| Hidden c s : quiet c = true -> Prepared c s
| Standard c s : D.safe c = true -> H.Bounded (heap s) -> Prepared c s
| Front c d s : quiet c = true ->
    (forall k mid, step P (exec P k) c s = Ok (Normal,mid) -> Prepared d mid) ->
    Prepared (Seq c d) s.

Definition start x u j tail :=
  Seq (Assign x (Ld64 1 (Const (W 0))))
  (Seq (Assign u (Binary BShr (Var x) (Const (W 40))))
  (Seq (Assign j (Binary BAnd (Var x) (Const (W 1099511627775))))
  (Seq (Ite (Compare Ule (Len64T 0 (Var u)) (Var j)) (Stop (Const (W 0))) Skip)
  (Seq (St64T 0 (Var u) (Var j) (Const (W 1)))
  (Seq (St64 1 (Const (W 0)) (Binary BAdd (Var x) (Const (W 1)))) tail))))).
Definition Shape (x u j : nat) :=
  (x = 3%nat /\ u = 6%nat /\ j = 7%nat) \/
  (x = 2%nat /\ u = 5%nat /\ j = 6%nat) \/
  (x = 2%nat /\ u = 4%nat /\ j = 5%nat).

Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add set64 len64
  bound poolTier poolIndex.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE bind heap locals setHeap setLoc Nat.eqb] in H;
  repeat rewrite plus in H; repeat rewrite shifted in H; repeat rewrite masked in H.

Lemma allocate x u j tail s :
  Shape x u j -> D.safe tail = true ->
  C.Hot (heap s) -> H.Bounded (heap s) -> Prepared (start x u j tail) s.
Proof.
  intros Form Tail Start Before. unfold start.
  apply Front; [reflexivity|]. intros k1 t1 A. reduce_body A.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body A; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop (heap s) = base) in At.
  subst base. injection A as Same1. subst t1.
  apply Front; [reflexivity|]. intros k2 t2 B.
  apply Front; [reflexivity|]. intros k3 t3 C.
  apply Front; [reflexivity|]. intros k4 t4 D.
  apply Front; [reflexivity|]. intros k5 t5 F.
  apply Front; [reflexivity|]. intros k6 t6 H.
  destruct Form as [[X [Y Z]]|[[X [Y Z]]|[X [Y Z]]]]; subst x u j.
  all: reduce_body B; injection B as Same2; subst t2;
    reduce_body C; injection C as Same3; subst t3; reduce_body D;
    destruct (U (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s))))) <=?
      U (poolIndex (poolTop (heap s)))); reduce_body D; [discriminate|];
    injection D as Same4; subst t4; reduce_body F;
    destruct (bound (poolIndex (poolTop (heap s)))
      (words (heap s) (tierA 0 (poolTier (poolTop (heap s)))))) eqn:Room;
    reduce_body F; [|discriminate]; injection F as Same5; subst t5; reduce_body H;
    match type of H with context [bound (W 0) ?xs] =>
      destruct (bound (W 0) xs) eqn:Top end; reduce_body H; [|discriminate];
    injection H as Same6; subst t6; apply Standard; [exact Tail|];
    exact (allocated (heap s) (proj1 Start) (proj2 Start) Room Top Before).
Qed.

Lemma primitive f fd s :
  G.pool f = true -> lookup P f = Some fd -> C.Hot (heap s) -> H.Bounded (heap s) ->
  Prepared (body fd) s.
Proof.
  intros Allowed Lookup Start Before. destruct (C.nested f) eqn:Nested.
  - unfold C.nested in Nested. apply existsb_exists in Nested as [g [Member Same]].
    apply String.eqb_eq in Same. subst f.
    destruct Member as [X|[X|[X|[]]]]; subst g.
    + rewrite AguaLPendingPoolPow.code in Lookup. injection Lookup as Eq. subst fd.
      exact (allocate 3 6 7
        (Seq (Assign 4 (Const (W 1))) (Seq (Assign 5 (Const (W 25))) AguaLPendingPoolPow.finish))
        s (or_introl (conj eq_refl (conj eq_refl eq_refl))) eq_refl Start Before).
    + rewrite AguaLPendingPoolSucc.pred_code in Lookup. injection Lookup as Eq. subst fd.
      exact (allocate 2 5 6
        (Seq (Call [3%nat] "nat_sub" [Var 0;Var 1;Var 2;Const (W 1)])
          (Seq (Call [4%nat] "intern_lit" [Binary BAdd (Var 2) (Const (W 1)); Var 3])
            (Return [Var 4]))) s
        (or_intror (or_introl (conj eq_refl (conj eq_refl eq_refl)))) eq_refl Start Before).
    + rewrite AguaLPendingPoolSucc.succ_code in Lookup. injection Lookup as Eq. subst fd.
      exact (allocate 2 4 5
        (Seq (Call [3%nat] "nat_add_lit" [Var 0;Var 1;Var 2;Const (W 1)]) (Return [Var 3])) s
        (or_intror (or_intror (conj eq_refl (conj eq_refl eq_refl)))) eq_refl Start Before).
  - apply Hidden. refine (closed _ checked _ _ _ Lookup).
    exact (halts _ Allowed Nested).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis RootNode : E.node root.
Hypothesis Entry : E.Entry initial.
Hypothesis Ordinary : G.ordinary root = true.
Hypothesis Before : H.Bounded initial.
Hypothesis Support : D.Leaves root fuel actual initial.

Lemma prefix owner k c s mid :
  D.safe c = true -> site owner (Datatypes.S k) c s ->
  H.Bounded (heap s) -> step P (exec P k) c s = Ok (Normal,mid) ->
  H.Bounded (heap mid).
Proof.
  intros Safe Path Start Run.
  refine (D.sound _ _ _ _ Support (Datatypes.S k) c owner s Normal mid Safe Path _ Start).
  rewrite exec_unroll. exact Run.
Qed.
Lemma hot owner k outputs f args s :
  G.pool f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  C.Hot (heap s).
Proof.
  intros Pool Path.
  pose proof (C.path _ _ _ _ _ _ _ _ RootNode Entry Path) as At.
  inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [C.quiet] in Quiet. rewrite Pool in Quiet. cbn [negb] in Quiet.
    rewrite andb_false_r in Quiet. discriminate.
  - exact Start.
Qed.

Theorem path owner n c s : site owner n c s -> Prepared c s.
Proof.
  intro Path.
  induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (Standard (body fd) (State initial (localsInit actual)) (D.closed _ D.checked _ _ Lookup Ordinary)
      Before).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|c' d' s' Quiet More]; subst.
    + apply Hidden. exact (proj1 (proj1 (andb_true_iff _ _) Quiet)).
    + apply Standard; [exact (proj1 (proj1 (andb_true_iff _ _) Safe))|exact Start].
    + exact (Hidden _ _ Quiet).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|c' d' s' Quiet More]; subst.
    + apply Hidden. exact (proj2 (proj1 (andb_true_iff _ _) Quiet)).
    + apply andb_true_iff in Safe as [A B].
      exact (Standard _ _ B (prefix _ _ _ _ _ A
        (@First _ _ _ _ _ _ _ _ _ Path) Start Prefix)).
    + exact (More _ _ Prefix).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + apply andb_true_iff in Quiet as [A B]. apply Hidden. destruct value; assumption.
    + apply andb_true_iff in Safe as [A B]. apply Standard; [destruct value; assumption|exact Start].
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + exact (Hidden a s Quiet).
    + exact (Standard a s Safe Start).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + exact (Hidden (While test a) mid Quiet).
    + apply Standard; [exact Safe|exact (prefix owner k a s mid Safe
        (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard) Start Body)].
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + cbn [quiet] in Quiet. apply andb_true_iff in Quiet as [Stop _].
      apply Hidden. exact (closed _ checked _ _ Stop Lookup).
    + cbn [D.safe] in Safe. apply orb_true_iff in Safe as [Go|Other].
      * apply Standard; [exact (D.closed _ D.checked _ _ Lookup Go)|exact Start].
      * unfold D.valid in Other. apply orb_true_iff in Other as [Intern|Pool].
        -- apply andb_true_iff in Intern as [Accepted _]. apply Hidden.
           exact (closed _ checked _ _ (intern _ Accepted) Lookup).
        -- apply andb_true_iff in Pool as [Accepted _].
           exact (primitive f fd (State (heap s) (localsInit values)) Accepted Lookup
             (hot _ _ _ _ _ _ Accepted Path) Start).
Qed.

Theorem sites : L.Bounds root fuel actual initial.
Proof.
  intros owner k outputs f args s values replies t Pool Path Args Run.
  pose proof (path _ _ _ _ Path) as At.
  inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [quiet] in Quiet. rewrite Pool in Quiet. cbn [negb] in Quiet.
    rewrite andb_false_r in Quiet. discriminate.
  - exact Start.
Qed.
Theorem bounds : H.Bounds root fuel actual initial.
Proof.
  intros owner k outputs f args s values replies t Pool Short Path Args Run.
  exact (sites _ _ _ _ _ _ _ _ _ Pool Path Args Run).
Qed.
End Root.
End AguaLPendingHighPath.
