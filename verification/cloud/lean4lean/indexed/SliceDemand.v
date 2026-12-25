From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import SliceNames SliceRaw AutoPriorOrder.
From Joint Require SliceGrow.

(** Extract all old calls at the request boundary. In well-shaped
    requests each target of the batch has a local position, even if
    a forward reference later fails public admission. *)
Fixpoint refs (e:expr) : list name :=
  match e with
  | EApp (EConst n []) t=>n::refs t
  | _=>[]
  end.
Definition calls_in e :=
  match e with ELam _ _ _ t=>refs t | _=>[] end.
Definition deps env n :=
  match find_decl n env with
  | Some (Build_declaration _ _ _ (Some v) _ _)=>calls_in v
  | _=>[]
  end.
Definition uses r :=
  match r with InputDefinition _ _ _ _ v _=>calls_in v | _=>[] end.
Definition outside ns (n:name) := if in_dec equal n ns then false else true.
Definition needed rs := filter (outside (map title rs)) (flat_map uses rs).

Lemma external ns n : outside ns n=true <-> ~In n ns.
Proof. unfold outside. destruct (in_dec _ _ _);intuition discriminate. Qed.

Lemma read xs : refs (term xs)=xs.
Proof. induction xs;cbn [term refs];congruence. Qed.

Lemma children a env n p : row a env n p ->
  find_decl n env=Some (named a n (deps env n)) /\ incl (deps env n) p.
Proof.
  intros (xs & sub & hit).
  assert (e:deps env n=xs).
  { unfold deps. rewrite hit. apply read. }
  now rewrite e.
Qed.

Definition closed env (ns:list name) :=
  forall n,In n ns -> incl (deps env n) ns.
Lemma closure p a env : readable p a env -> closed env p.
Proof.
  induction p as [|n ns ih] using rev_ind;[intros _ x []|].
  rewrite snoc. intros (ok & _ & seen) x hit.
  apply incl_appl. apply in_app_or in hit as [m|[<-|[]]].
  - exact (ih ok x m).
  - exact (proj2 (children seen)).
Qed.

Lemma needs p a env rs : AppendPickBatch.grammar p a env rs -> incl (needed rs) p.
Proof.
  rewrite raw. intros [_ rows] n mem.
  apply filter_In in mem as [hit old]. apply external in old.
  apply in_flat_map in hit as [r [m use]].
  apply Forall_forall with (x:=r) in rows as (x & xs & eq & sub);[|assumption].
  rewrite eq in use. change (In n (refs (term xs))) in use. rewrite read in use.
  specialize (sub _ use). apply in_app_or in sub. tauto.
Qed.

Theorem replace p q a env rs :
  AppendPickBatch.grammar p a env rs -> readable q a env -> incl (needed rs) q ->
  AppendPickBatch.grammar q a env rs.
Proof.
  rewrite !raw. intros [_ forms] ok sub. split;[assumption|].
  apply Forall_forall. intros r m.
  apply Forall_forall with (x:=r) in forms as (x & xs & eq & _);[|assumption].
  exists x,xs. split;[assumption|]. intros n use. apply in_or_app.
  destruct (in_dec equal n (map title rs)) as [yes|no];[now right|left].
  apply sub. apply filter_In. split;[|now apply external].
  apply in_flat_map. exists r. split;[assumption|]. rewrite eq.
  change (In n (refs (term xs))). now rewrite read.
Qed.

Print Assumptions external.
Print Assumptions read.
Print Assumptions children.
Print Assumptions closure.
Print Assumptions needs.
Print Assumptions replace.
