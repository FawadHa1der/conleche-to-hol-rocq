(** Level-parameter recursion passes the saved pair in locals 3 and 4,
    except that lp_let_tail receives it in 8 and 9. Check all calls,
    including those in the other procedures of the generated program. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads
  AguaLPendingWorkerGraphCode AguaLPendingPersistentCode AguaLPendingBlockPrepare
  AguaLPendingPinReadLevel AguaLPendingTempReplacementRows AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads
  AguaLPendingPersistentCode AguaLPendingTempReplacementRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempReplacementCode.
Local Notation P := AguaCheckerSourceProgram.

Definition carry f := existsb (String.eqb f)
  ["lp_go";"lp_app";"lp_fvar";"lp_forall";"lp_lam";"lp_let";"lp_let_tail";"lp_proj"].
Definition wanted f := carry f || (String.eqb f "sl_memo" || String.eqb f "sls_memo").
Definition index f := if String.eqb f "lp_let_tail" then 8%nat else 3%nat.
Definition reads_var x (e:option expr) :=
  match e with Some (Var a) => Nat.eqb x a | _ => false end.
Definition forwards x y (es:list expr) :=
  reads_var x (nth_error es y) && reads_var (Datatypes.S x) (nth_error es (Datatypes.S y)).
Definition leaves x ys :=
  negb (existsb (Nat.eqb x) ys || existsb (Nat.eqb (Datatypes.S x)) ys).
Fixpoint routes x c := match c with
  | Skip | Break | Return _ | Stop _ => true
  | Assign j _ => leaves x [j]
  | Seq a b | Ite _ a b => routes x a && routes x b
  | Call xs f es => leaves x xs &&
      ((AguaLPendingWorkerGraphCode.ordinary f || AguaLPendingWorkerGraphCode.leaf f) && active f) &&
      (negb (wanted f) || forwards x (index f) es)
  | _ => false
  end.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (wanted f)
  | _ => true
  end.
Definition accept o c := if carry o then routes (index o) c
  else String.eqb o "inst_lp_core" || quiet c.
Definition policy (p:program) := forallb (fun e => accept (fst e) (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd -> accept o (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd. exact Head.
  - exact (IH Tail _ _ At).
Qed.

Local Opaque AguaCheckerSourceProgram W U run exec invoke.
Definition Holds x s := Saved (heap s) (locals s x) (locals s (Datatypes.S x)).
Lemma argument es i x s vs :
  nth_error es i = Some (Var x) -> evalArgs es s = Ok vs -> localsInit vs i = locals s x.
Proof.
  revert i vs. induction es as [|e es IH];intros i vs At Args.
  - destruct i;discriminate.
  - cbn [evalArgs] in Args. destruct (bind_ok Args) as [v [Value Rest]].
    destruct (bind_ok Rest) as [ws [Later Done]]. injection Done as Values. subst vs.
    destruct i as [|i].
    + cbn [nth_error] in At. injection At as Same. subst e. cbn [evalE] in Value.
      injection Value as Eq. subst v. reflexivity.
    + exact (IH i ws At Later).
Qed.
Lemma source x e : reads_var x e = true -> e = Some (Var x).
Proof.
  destruct e as [a|];[destruct a|];cbn [reads_var];try discriminate.
  intro Eq. apply Nat.eqb_eq in Eq. now rewrite Eq.
Qed.
Lemma passed x y es s vs : forwards x y es = true -> evalArgs es s = Ok vs ->
  Holds x s -> Holds y (State (heap s) (localsInit vs)).
Proof.
  intros Pair Args Before. unfold forwards in Pair. apply andb_true_iff in Pair as [A B].
  apply source in A. apply source in B.
  unfold Holds. cbn [heap locals].
  rewrite (argument _ _ _ _ _ A Args),(argument _ _ _ _ _ B Args). exact Before.
Qed.
Lemma prefix x k c s t :
  routes x c = true -> Holds x s -> step P (exec P k) c s = Ok (Normal,t) -> Holds x t.
Proof.
  revert s t. induction c as
    [|j e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier i e|dest di src si n|dest di src si n|
     j src i e classes|a tier i e];
    intros s t Safe Before Run; cbn [routes] in Safe; try discriminate Safe.
  - cbn [step] in Run. injection Run as Same. now subst t.
  - cbn [step] in Run. destruct (bind_ok Run) as [v [_ Done]]. injection Done as Last.
    subst t. unfold leaves in Safe. apply negb_true_iff in Safe.
    apply orb_false_iff in Safe as [A B]. cbn [existsb] in A,B.
    apply orb_false_iff in A as [A _]. apply orb_false_iff in B as [B _].
    unfold Holds. cbn [heap locals setLoc]. rewrite A,B. exact Before.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [First Rest]]. destruct flag;try discriminate Rest.
    exact (IHb _ _ B (IHa _ _ A Before First) Rest).
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [v [_ Branch]]. destruct v.
    + exact (IHa _ _ A Before Branch).
    + exact (IHb _ _ B Before Branch).
  - discriminate Run.
  - cbn [step] in Run. destruct (bind_ok Run) as [vs [_ Done]]. discriminate Done.
  - apply andb_true_iff in Safe as [Safe _]. apply andb_true_iff in Safe as [Keep Safe].
    apply andb_true_iff in Safe as [Graph Cell].
    pose proof (AguaLPendingTempReplacementRows.preserve k (Call xs f args) s t
      (locals s x) (locals s (Datatypes.S x)) Graph Cell Run Before) as After.
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
      as (vs & replies & mid & _ & Call & Last). subst t.
    unfold leaves in Keep. apply negb_true_iff in Keep. apply orb_false_iff in Keep as [A B].
    unfold Holds. rewrite (AguaLPendingBlockPrepare.slots _ _ _ _ A),
      (AguaLPendingBlockPrepare.slots _ _ _ _ B),(@invoke_locals _ _ _ _ _ _ _ Call).
    exact After.
  - cbn [step] in Run. destruct (bind_ok Run) as [v [_ Done]]. discriminate Done.
Qed.
End AguaLPendingTempReplacementCode.
Print Assumptions AguaLPendingTempReplacementCode.prefix.
