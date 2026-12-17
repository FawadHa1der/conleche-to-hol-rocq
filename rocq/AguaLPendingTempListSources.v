(** Reduce reached list interner arguments to the two actual
    producer inputs. The pool cursor state is already established on
    each path to a primitive, before the producer is entered. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLPendingLqPath AguaLPendingNameFrame
  AguaLProtectedArray AguaLPendingPersistentCode AguaLPendingPoolLists
  AguaLPendingWorkerGraphCode AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolCursor
  AguaLPendingTempHandles AguaLPendingTempListCopy AguaLPendingTempListPublish
  AguaLPendingTempListProducers AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPendingLqPath AguaLPendingTempHandles
  AguaLPendingTempListProducers.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListSources.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U run exec invoke.

Definition At n c s := match n with O => True | Datatypes.S k => Scope k c s end.
Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : AguaLPendingWorkerPoolEntry.node root.
Hypothesis Entry : AguaLPendingWorkerPoolEntry.Entry initial.
Hypothesis Outside : AguaLPendingTempListPublish.producer root = false.
Definition Sources :=
  (forall owner k outputs args s vs,
    site owner (Datatypes.S k) (Call outputs "spn_ls" args) s ->
    evalArgs args s = Ok vs ->
    AguaLPendingTempListCopy.Span (heap s) (localsInit vs 0) (localsInit vs 1)) /\
  (forall owner k outputs args s vs,
    site owner (Datatypes.S k) (Call outputs "str_ls1" args) s ->
    evalArgs args s = Ok vs -> Low (localsInit vs 0)).
Hypothesis Narrow : Sources.
Lemma hot owner k outputs f args s :
  AguaLPendingWorkerGraphCode.pool f = true ->
  site owner (Datatypes.S k) (Call outputs f args) s ->
  AguaLPendingWorkerPoolCursor.Hot (heap s).
Proof.
  intros Pool Path.
  pose proof (AguaLPendingWorkerPoolCursor.path _ _ _ _ _ _ _ _ Root Entry Path) as Where.
  inversion Where as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [AguaLPendingWorkerPoolCursor.quiet] in Quiet. rewrite Pool in Quiet.
    cbn [negb] in Quiet. rewrite andb_false_r in Quiet. discriminate.
  - exact Start.
Qed.
Lemma path owner n c s : site owner n c s -> At n c s.
Proof.
  pose proof (proj1 Root) as Active.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|].
    pose proof (AguaLPendingTempListProducers.closed _ AguaLPendingTempListProducers.checked
      _ _ Lookup Active) as Which. rewrite Outside in Which.
    exact (AguaLPendingTempListProducers.trivial _ _ _ Which).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - specialize (IH value Guard). destruct value;exact IH.
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - pose proof (AguaLPendingNameFrame.prefix
      (AguaLProtectedArray.arraySafeb 136 AguaLPendingPersistentCode.active)
      (fun _:mem => True) (AguaLPendingNameFrame.array_closed 136 (or_introl eq_refl))
      (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
      _ _ _ _ _ _ _ _ Active Path) as Enabled.
    destruct k as [|k];[exact I|].
    pose proof (AguaLPendingTempListProducers.closed _ AguaLPendingTempListProducers.checked
      _ _ Lookup (proj1 Enabled)) as Which.
    apply orb_true_iff in Which as [Special|Other].
    2: { exact (AguaLPendingTempListProducers.trivial _ _ _ Other). }
    unfold AguaLPendingTempListPublish.producer in Special.
    apply orb_true_iff in Special as [Many|One].
    + apply String.eqb_eq in Many. subst f. rewrite AguaLPendingPoolLists.lists_code in Lookup.
      injection Lookup as Eq. subst fd.
      exact (AguaLPendingTempListProducers.many k (heap s) values
        (hot _ _ _ "spn_ls" _ _ eq_refl Path) (proj1 Narrow _ _ _ _ _ _ Path Args)).
    + apply String.eqb_eq in One. subst f. rewrite AguaLPendingPoolLists.str_code in Lookup.
      injection Lookup as Eq. subst fd.
      exact (AguaLPendingTempListProducers.one k (heap s) values
        (hot _ _ _ "str_ls1" _ _ eq_refl Path) (proj2 Narrow _ _ _ _ _ _ Path Args)).
Qed.
Theorem inputs : AguaLPendingTempListPublish.Inputs root fuel actual initial.
Proof.
  intros owner k outputs args s o n replies t Path Eval _.
  exact (path _ _ _ _ Path eq_refl o n Eval).
Qed.
End Root.
End AguaLPendingTempListSources.
Print Assumptions AguaLPendingTempListSources.inputs.
