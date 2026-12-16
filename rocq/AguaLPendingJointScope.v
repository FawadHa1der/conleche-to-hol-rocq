(** Extra invariants for the joint key/cache induction. Array 53 may
    temporarily fail Table while ilpl_put constructs a row or while
    ilpl_clear advances its generation. Those two bodies contain no
    calls. Their invocation lemmas restore Table at the boundary.
    Every sl_memo hit uses the Table at that invocation's entry. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingChildRead AguaLPendingKeyScope
  AguaLPendingMemoSortHits AguaLPendingMemoSortPath AguaLPendingMemoSortRows
  AguaLPendingMemoSortArgument AguaLPendingMemoSortFrame
  AguaLPendingMemoSortPut AguaLPendingMemoSortClear AguaLPendingMemoSortProgram
  AguaCheckerSourcePart022 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingJointScope.
Local Notation P := AguaCheckerSourceProgram.
Module K := AguaLPendingKeyScope.
Module C := AguaLPendingChildRead.
Module M := AguaLPendingMemoSortFrame.
Module R := AguaLPendingMemoSortRows.
Module H := AguaLPendingMemoSortPath.
Module V := AguaLPendingMemoSortArgument.

Definition Names root fuel args initial :=
  K.Params root fuel args initial "str_param_sort" /\
  K.Params root fuel args initial "lv_intern".
Lemma name_at root fuel args initial owner k xs f es s values :
  Names root fuel args initial ->
  Reach root fuel args initial owner (Datatypes.S k) (Call xs f es) s ->
  evalArgs es s = Ok values -> K.NameAt owner f (heap s) values.
Proof.
  intros [StringParam LevelParam] Site Eval Eq [Who|Who] x Same;
    subst values f owner;[exact (StringParam _ _ _ _ _ Site Eval)|exact (LevelParam _ _ _ _ _ Site Eval)].
Qed.
Fixpoint no_calls c := match c with
  | Seq a b | Ite _ a b => no_calls a && no_calls b
  | While _ a => no_calls a
  | Call _ _ _ => false
  | _ => true
  end.
Definition check o c := if M.modifies o then no_calls c else M.safe c.
Definition Table o m := M.modifies o = false -> R.Table m.
Definition Info o n c s :=
  check o c = true /\ Table o (heap s) /\ H.At o n c s /\ V.At n c s.
Definition Complete n c s t := match n with
  | O => True
  | Datatypes.S k => V.Completed k c s t
  end.
Lemma profile o fd : ordinary o = true -> lookup P o = Some fd -> check o (body fd) = true.
Proof.
  intros Go Find. unfold check. destruct (M.modifies o) eqn:Changes.
  - apply orb_true_iff in Changes as [Put|Clear].
    + apply String.eqb_eq in Put. subst o. rewrite AguaLPendingMemoSortProgram.code in Find.
      injection Find as Same. subst fd. reflexivity.
    + apply String.eqb_eq in Clear. subst o. rewrite AguaLPendingMemoSortClear.code in Find.
      injection Find as Same. subst fd. reflexivity.
  - apply (proj1 (M.closed _ M.checked _ _ Find)). unfold M.ordinaryCall. rewrite Go,Changes. reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram W U invoke exec.
Lemma enter o n fd s : ordinary o = true -> lookup P o = Some fd ->
  R.Table (heap s) -> Info o n (body fd) s.
Proof.
  intros Go Find Before. split;[exact (profile _ _ Go Find)|]. split;[intros _;exact Before|].
  split;[|exact (V.fresh _ _ _ _ Find)]. intros Same. subst o.
  rewrite AguaLPendingMemoSortHits.code in Find. injection Find as Eq. subst fd.
  destruct n as [|k];[exact I|]. exact (H.enter _ _ (R.cached _ Before)).
Qed.
Lemma available o k xs f es s :
  Info o (Datatypes.S k) (Call xs f es) s -> R.Table (heap s).
Proof.
  intros [Code [Stored _]]. apply Stored. unfold check in Code.
  destruct (M.modifies o);[discriminate|reflexivity].
Qed.
Lemma first o k a b s : Info o (Datatypes.S k) (Seq a b) s -> Info o (Datatypes.S k) a s.
Proof.
  intros [Code [Stored [Hit Value]]]. split.
  - unfold check in Code |- *. destruct (M.modifies o);exact (proj1 (proj1 (andb_true_iff _ _) Code)).
  - exact (conj Stored (conj (fun Same => proj1 (Hit Same)) (proj1 Value))).
Qed.
Lemma second o k a b s u : Info o (Datatypes.S k) (Seq a b) s ->
  step P (exec P k) a s = Ok (Normal,u) ->
  Table o (heap u) -> Complete (Datatypes.S k) a s u -> Info o (Datatypes.S k) b u.
Proof.
  intros [Code [_ [Hit Value]]] Run Stored Done. split.
  - unfold check in Code |- *. destruct (M.modifies o);exact (proj2 (proj1 (andb_true_iff _ _) Code)).
  - exact (conj Stored (conj (fun Same => proj2 (Hit Same) u Run) (proj2 Value u Run Done))).
Qed.
Lemma branch o k test a b s v :
  Info o (Datatypes.S k) (Ite test a b) s -> evalC test s = Ok v ->
  Info o (Datatypes.S k) (if v then a else b) s.
Proof.
  intros [Code [Stored [Hit Value]]] Guard. split.
  - unfold check in Code |- *. destruct (M.modifies o);apply andb_true_iff in Code;destruct v;
      [exact (proj1 Code)|exact (proj2 Code)|exact (proj1 Code)|exact (proj2 Code)].
  - split;[exact Stored|]. split.
    + intro Same. pose proof (Hit Same v Guard) as Selected. destruct v;exact Selected.
    + pose proof (Value v Guard) as Selected. destruct v;exact Selected.
Qed.
Lemma loop o k test a s :
  Info o (Datatypes.S k) (While test a) s -> Info o (Datatypes.S k) a s.
Proof.
  intros [Code [Stored [Hit Value]]]. split.
  - unfold check in Code |- *. destruct (M.modifies o);exact Code.
  - exact (conj Stored (conj (fun Same => False_rect _ (Hit Same)) (Value k s))).
Qed.
Lemma again o k test a s u :
  Info o (Datatypes.S k) (While test a) s -> Table o (heap u) -> Info o k (While test a) u.
Proof.
  intros [Code [_ [Hit Value]]] Stored. split;[exact Code|]. split;[exact Stored|]. split.
  - intros Same. exact (False_rect _ (Hit Same)).
  - destruct k;[exact I|exact Value].
Qed.
Lemma hit o k es s : Info o (Datatypes.S k) (Return es) s -> K.HitAt o es s.
Proof.
  intros [_ [_ [At _]]] Owner Eq. subst es. exact (At Owner).
Qed.
Lemma update o c m t :
  check o c = true -> (M.safe c = true -> M.Fixed m t) ->
  Table o m -> C.Good m -> C.Post m t -> Table o t.
Proof.
  intros Code Framed Stored Good Post Clear. unfold check in Code. rewrite Clear in Code.
  exact (M.same _ _ (Framed Code) (Stored Clear) (fun x => C.preserve _ _ x Good Post)).
Qed.
Lemma restore o k xs f es s values replies u :
  Info o (Datatypes.S k) (Call xs f es) s ->
  evalArgs es s = Ok values -> invoke P (exec P k) f values s = Ok (replies,u) ->
  C.Good (heap s) -> C.Post (heap s) (heap u) -> Table f (heap u) ->
  R.Table (heap u).
Proof.
  intros Info Args Call Good Post Conditional.
  pose proof (available _ _ _ _ _ _ Info) as Stored.
  destruct (M.modifies f) eqn:Edit;[|exact (Conditional Edit)].
  apply orb_true_iff in Edit as [Put|Clear].
  - apply String.eqb_eq in Put. subst f.
    exact (AguaLPendingMemoSortPut.put _ _ _ _ _ Call Stored
      (proj2 (proj2 (proj2 Info)) eq_refl _ Args) (fun x => C.preserve _ _ x Good Post)).
  - apply String.eqb_eq in Clear. subst f.
    exact (AguaLPendingMemoSortClear.reset _ _ _ _ _ Call (fun j => proj1 (Stored j))).
Qed.
Lemma completed k xs f es s vs replies u :
  evalArgs es s = Ok vs -> invoke P (exec P k) f vs s = Ok (replies,u) ->
  K.Result f replies (heap u) -> Complete (Datatypes.S k) (Call xs f es) s (setLocs u xs replies).
Proof.
  intros Args Call Value outputs expressions Eq inputs response after Eval Run Last.
  injection Eq as X Name Es. subst f outputs expressions. rewrite Args in Eval.
  injection Eval as Inputs. subst inputs. rewrite Call in Run. injection Run as Replies End.
  subst response after. exact Value.
Qed.
End AguaLPendingJointScope.
Print Assumptions AguaLPendingJointScope.restore.
