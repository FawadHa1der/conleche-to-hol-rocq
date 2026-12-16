(** The original Reach relation also visits invocations inside each pool
    primitive. Only nat_pow, nat_pred_lit and nat_succ_lit can reach
    another primitive. They first reserve a single high-tier limb and
    then run a suffix accepted by the ordinary pool policy. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingWorkerPoolEntry AguaLPendingWorkerLeaves AguaLPendingPoolSites
  AguaLPendingPoolArithmetic AguaLPendingWorkerGraphCode AguaLPendingPoolPow
  AguaLPendingPoolSucc AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolCursor.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module E := AguaLPendingWorkerPoolEntry.
Module L := AguaLPendingWorkerLeaves.
Module Sites := AguaLPendingPoolSites.
Module Math := AguaLPendingPoolArithmetic.

Definition nested f := existsb (String.eqb f) ["nat_pow";"nat_pred_lit";"nat_succ_lit"].
Definition stop f :=
  (Sites.special f && negb (nested f)) || existsb (String.eqb f)
    ["add_carry";"div_add";"div_shl1";"div_step";"div_sub";"intern_lit";"intern_ls";
     "limbs_eq";"lit_find";"lit_hash";"lit_match";"lit_push";"ls_find";"ls_match";
     "ls_push";"mac_hi";"nat_limb";"nat_trim";"spn_pool";"sub_borrow"].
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

Definition Hot m := Upper m /\ High m.
Lemma keeps m t : Keeps m t -> Hot m -> Hot t.
Proof.
  intros Keep [Small High1]. destruct (Keep Small High1) as [A [B _]]. exact (conj A B).
Qed.
Inductive Prepared : stmt -> state -> Prop :=
| Hidden c s : quiet c = true -> Prepared c s
| Standard c s : L.accepts Sites.rules c = true -> Hot (heap s) -> Prepared c s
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
  Shape x u j -> L.accepts Sites.rules tail = true ->
  Hot (heap s) -> Prepared (start x u j tail) s.
Proof.
  intros Form Tail Start. unfold start.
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
    exact (keeps _ _ (single (heap s) _ (W 1) (proj2 Start) Room eq_refl) Start).
Qed.

Lemma primitive f fd s :
  Sites.special f = true -> lookup P f = Some fd -> Hot (heap s) ->
  Prepared (body fd) s.
Proof.
  intros Allowed Lookup Start. destruct (nested f) eqn:Nested.
  - unfold nested in Nested. apply existsb_exists in Nested as [g [Member Same]].
    apply String.eqb_eq in Same. subst f.
    destruct Member as [X|[X|[X|[]]]]; subst g.
    + rewrite AguaLPendingPoolPow.code in Lookup. injection Lookup as Eq. subst fd.
      exact (allocate 3 6 7
        (Seq (Assign 4 (Const (W 1))) (Seq (Assign 5 (Const (W 25))) AguaLPendingPoolPow.finish))
        s (or_introl (conj eq_refl (conj eq_refl eq_refl))) eq_refl Start).
    + rewrite AguaLPendingPoolSucc.pred_code in Lookup. injection Lookup as Eq. subst fd.
      exact (allocate 2 5 6
        (Seq (Call [3%nat] "nat_sub" [Var 0;Var 1;Var 2;Const (W 1)])
          (Seq (Call [4%nat] "intern_lit" [Binary BAdd (Var 2) (Const (W 1)); Var 3])
            (Return [Var 4]))) s
        (or_intror (or_introl (conj eq_refl (conj eq_refl eq_refl)))) eq_refl Start).
    + rewrite AguaLPendingPoolSucc.succ_code in Lookup. injection Lookup as Eq. subst fd.
      exact (allocate 2 4 5
        (Seq (Call [3%nat] "nat_add_lit" [Var 0;Var 1;Var 2;Const (W 1)]) (Return [Var 3])) s
        (or_intror (or_intror (conj eq_refl (conj eq_refl eq_refl)))) eq_refl Start).
  - apply Hidden. refine (closed _ checked _ _ _ Lookup).
    unfold stop. rewrite Allowed,Nested. reflexivity.
Qed.

Lemma prefix k c s mid :
  L.accepts Sites.rules c = true -> Hot (heap s) ->
  step P (exec P k) c s = Ok (Normal,mid) -> Hot (heap mid).
Proof.
  intros Safe Start Run. refine (keeps _ _ _ Start).
  refine (L.sound Sites.rules Keeps Sites.checked
    (fun m t S => same m t (proj1 S) (proj2 S)) chain (Sites.leaves Math.all_operations)
    (Datatypes.S k) c s Normal mid Safe _).
  rewrite exec_unroll. exact Run.
Qed.

Theorem path root fuel actual initial owner n c s :
  E.node root -> E.Entry initial ->
  Reach root fuel actual initial owner n c s -> Prepared c s.
Proof.
  intros [_ [_ Ordinary]] [_ [Before [_ HotStart]]] Path.
  induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (Standard (body fd) (State initial (localsInit actual)) (L.closed _ _ Sites.checked _ _ Ordinary Lookup)
      (conj (proj1 Before) HotStart)).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|c' d' s' Quiet More]; subst.
    + apply Hidden. exact (proj1 (proj1 (andb_true_iff _ _) Quiet)).
    + apply Standard; [exact (proj1 (proj1 (andb_true_iff _ _) Safe))|exact Start].
    + exact (Hidden _ _ Quiet).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|c' d' s' Quiet More]; subst.
    + apply Hidden. exact (proj2 (proj1 (andb_true_iff _ _) Quiet)).
    + apply andb_true_iff in Safe as [A B].
      exact (Standard _ _ B (prefix _ _ _ _ A Start Prefix)).
    + exact (More _ _ Prefix).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + apply andb_true_iff in Quiet as [A B]. apply Hidden. destruct value; assumption.
    + apply andb_true_iff in Safe as [A B]. apply Standard; [destruct value; assumption|exact Start].
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + exact (Hidden a s Quiet).
    + exact (Standard a s Safe Start).
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + exact (Hidden (While test a) mid Quiet).
    + apply Standard; [exact Safe|exact (prefix k a s mid Safe Start Body)].
  - inversion IH as [c' s' Quiet|c' s' Safe Start|]; subst.
    + cbn [quiet] in Quiet. apply andb_true_iff in Quiet as [Stop _].
      apply Hidden. exact (closed _ checked _ _ Stop Lookup).
    + cbn [L.accepts] in Safe. apply orb_true_iff in Safe as [Go|Other].
      * apply Standard; [exact (L.closed _ _ Sites.checked _ _ Go Lookup)|exact Start].
      * apply andb_true_iff in Other as [Special _].
        exact (primitive f fd (State (heap s) (localsInit values)) Special Lookup Start).
Qed.

Lemma allowed f : G.pool f = true -> L.ordinary Sites.rules f = false.
Proof.
  intro Pool. unfold G.pool in Pool.
  apply existsb_exists in Pool as [g [Member Same]]. apply String.eqb_eq in Same. subst f.
  destruct Member as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]]]]];
    subst g; reflexivity.
Qed.

Theorem call root fuel actual initial owner k outputs f args s values replies t :
  E.node root -> E.Entry initial -> G.pool f = true ->
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  High (heap s) /\ Keeps (heap s) (heap t).
Proof.
  intros Root Entry Pool Reachable Args Run.
  pose proof (path _ _ _ _ _ _ _ _ Root Entry Reachable) as At.
  inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [quiet] in Quiet. rewrite Pool in Quiet. cbn [negb] in Quiet. rewrite andb_false_r in Quiet. discriminate.
  - cbn [L.accepts] in Safe. rewrite (allowed f Pool) in Safe.
    change (L.leaf Sites.rules f && L.admits Sites.rules f args = true) in Safe.
    apply andb_true_iff in Safe as [Leaf Arity].
    exact (conj (proj2 Start) (Sites.leaves Math.all_operations k f args values s replies t
      Leaf Arity Args Run)).
Qed.
End AguaLPendingWorkerPoolCursor.
