(** str_ls1 and spn_ls cannot grow the list table before their
    intern_ls call. The remaining pool subgraph preserves both counts.
    The same width condition covers all reached intern_ls inputs. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLProtectedControlCell AguaLReadOnlyCalls AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerInternerFrame AguaLPendingWorkerPoolFrame
  AguaLPendingPoolLists AguaLPendingTempListFresh AguaLPendingTempListRead
  AguaCheckerSourceProgram AguaCheckerSourcePart047 AguaCheckerSourcePart048.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLProtectedControlCell AguaLReadOnlyCalls AguaLPendingLqPath AguaLPendingTempListFresh.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPublish.
Local Notation P := AguaCheckerSourceProgram.

Definition producer f := String.eqb f "spn_ls" || String.eqb f "str_ls1".
Definition fixed f := AguaLPendingWorkerPoolFrame.below f &&
  negb (producer f || String.eqb f "intern_ls" || String.eqb f "ls_push").
Definition cell u := add (countAddress (constructorSchema CLevels)) u.
Definition clean c :=
  controlSafeb (cell (W 0)) fixed c && controlSafeb (cell (W 1)) fixed c.
Lemma checked u : U u < 2 -> ControlClosed (cell u) fixed P.
Proof.
  intro Small. apply control_program_closed. destruct (tier_small_cases _ Small) as [->| ->];
    vm_compute;reflexivity.
Qed.
Lemma others f : AguaLPendingWorkerGraphCode.pool f = true ->
  producer f = false -> fixed f = true.
Proof.
  intros Pool No. unfold fixed,AguaLPendingWorkerPoolFrame.below. rewrite Pool,No.
  destruct (String.eqb f "intern_ls") eqn:I;[apply String.eqb_eq in I;subst f;discriminate Pool|].
  destruct (String.eqb f "ls_push") eqn:J;[apply String.eqb_eq in J;subst f;discriminate Pool|].
  reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma locked k c s r t : clean c = true -> step P (exec P k) c s = Ok (r,t) ->
  forall u, U u < 2 -> rows (heap t) u = rows (heap s) u.
Proof.
  intros Both Run u Tier. apply andb_true_iff in Both as [Lo Hi].
  assert (Safe : controlSafeb (cell u) fixed c = true).
  { destruct (tier_small_cases _ Tier) as [->| ->];assumption. }
  unfold rows. apply (f_equal U).
  exact (step_control_preserved _ _ _ _ (checked _ Tier)
    (exec_control_preserved _ _ _ k (checked _ Tier)) c s r t Safe Run).
Qed.
Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Inputs := forall owner k outputs args s o n replies t,
  site owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] ->
  invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
  Payload (heap s) o n.
Hypothesis Width : Inputs.
Lemma publish owner k outputs args s values replies t :
  site owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) "intern_ls" values s = Ok (replies,t) ->
  Fresh (heap s) (heap t).
Proof.
  intros Path Args Run.
  pose proof (AguaLPendingWorkerInternerFrame.size CLevels _ _ _ _ _ _ _ _ _ _ Path Args) as Len.
  change (List.length values = 2%nat) in Len.
  destruct values as [|o [|n [|a tail]]];try discriminate Len.
  exact (AguaLPendingTempListFresh.intern _ _ _ _ _ _ Run
    (Width _ _ _ _ _ _ _ _ _ Path Args Run)).
Qed.
Definition Good owner k c := forall s r t, site owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) -> Fresh (heap s) (heap t).
Lemma earlier owner k a b : clean a = true -> Good owner k b -> Good owner k (Seq a b).
Proof.
  intros Safe Tail s r t Path Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [First Rest]].
  pose proof (locked _ _ _ _ _ Safe First) as Keep.
  intros u i Tier New. rewrite <- (Keep _ Tier) in New.
  destruct flag.
  - exact (Tail _ _ _ (@Second _ _ _ _ _ _ _ _ _ _ Path First) Rest _ _ Tier New).
  - injection Rest as Signal End. subst t. lia.
  - injection Rest as Signal End. subst t. lia.
Qed.
Lemma last owner k outputs args b :
  readOnlyCallsb (String.eqb "ls_node") b = true ->
  Good owner k (Seq (Call outputs "intern_ls" args) b).
Proof.
  intros Safe s r t Path Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [First Rest]].
  destruct (bind_ok First) as [vs [Eval Next]].
  destruct (bind_ok Next) as [[replies u] [Call Done]].
  injection Done as Signal Last. subst flag mid.
  pose proof (read_only_step _ _ _ AguaLPendingTempListRead.closed
    (read_only_exec _ _ AguaLPendingTempListRead.closed k) b _ r t Safe Rest) as Final.
  rewrite Final,setLocs_heap. exact (publish _ _ _ _ _ _ _ _ (@AguaLPendingLqPath.First _ _ _ _ _ _ _ _ _ Path) Eval Call).
Qed.
Lemma single k : Good "str_ls1" k (body AguaCheckerSourceFn1549).
Proof.
  cbn [body AguaCheckerSourceFn1549]. do 6 (apply earlier;[reflexivity|]). apply last. reflexivity.
Qed.
Lemma many k : Good "spn_ls" k (body AguaCheckerSourceFn1531).
Proof.
  cbn [body AguaCheckerSourceFn1531]. do 7 (apply earlier;[reflexivity|]). apply last. reflexivity.
Qed.
Lemma enters owner k outputs f args s values replies t fd :
  lookup P f = Some fd -> (forall j, Good f j (body fd)) ->
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) -> Fresh (heap s) (heap t).
Proof.
  intros Lookup Body Path Args Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run) as (r & u & Start & _ & End).
  subst t. destruct k as [|k];[rewrite exec_zero in Start;discriminate|].
  rewrite exec_unroll in Start.
  exact (Body k _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Start).
Qed.
Theorem pool owner k outputs f args s values replies t :
  AguaLPendingWorkerGraphCode.pool f = true ->
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) -> Fresh (heap s) (heap t).
Proof.
  intros Pool Path Args Run. destruct (producer f) eqn:E.
  - unfold producer in E. apply orb_true_iff in E as [Many|One].
    + apply String.eqb_eq in Many. subst f.
      exact (enters _ _ _ _ _ _ _ _ _ _ AguaLPendingPoolLists.lists_code many Path Args Run).
    + apply String.eqb_eq in One. subst f.
      exact (enters _ _ _ _ _ _ _ _ _ _ AguaLPendingPoolLists.str_code single Path Args Run).
  - intros u i Small New.
    assert (Same : count (constructorSchema CLevels) (heap t) u =
                   count (constructorSchema CLevels) (heap s) u).
    { exact (call_control_preserved _ _ _ k _ _ _ _ _ (checked _ Small) (others _ Pool E) Run). }
    unfold rows in New. rewrite Same in New. lia.
Qed.
End Root.
End AguaLPendingTempListPublish.
Print Assumptions AguaLPendingTempListPublish.pool.
