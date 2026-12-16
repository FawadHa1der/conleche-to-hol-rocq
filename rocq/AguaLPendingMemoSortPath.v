(** At any reachable sl_memo hit, it suffices to know the initial cache
    of that invocation. No successful suffix of the invocation is used. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLPendingLqPath AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortHits AguaCheckerSourceProgram AguaCheckerSourcePart047.
Import ListNotations X64Words AguaL AguaLPendingLqPath AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortHits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortPath.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U ld64 exec invoke run.

Definition read s := forall x,
  ld64 (heap s) (tier0 53) (address s) = Ok x -> Readable (heap s) x.
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid, step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite test a b => forall flag, evalC test s = Ok flag ->
      if flag then Scope k a s else Scope k b s
  | While _ _ => False
  | Return [Ld64 53 _] => read s
  | _ => True
  end.
Definition At owner n c s := owner = "sl_memo" ->
  match n with O => True | Datatypes.S k => Scope k c s end.

Lemma enter k s : Cache (heap s) -> Scope k (body AguaCheckerSourceFn1515) s.
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1515]. split;[exact I|]. intros mid Lookup.
  split.
  - intros [|] Guard;[|exact I]. intros x. exact (hit k s mid x Before Lookup Guard).
  - intros u _. split;[exact I|]. intros v _. split;[intros [|] _;exact I|].
    intros a _. split;[exact I|]. intros b _. split;[exact I|]. intros c _. exact I.
Qed.
Definition Entries root fuel args initial := forall k s,
  Reach root fuel args initial "sl_memo" (Datatypes.S k) (body AguaCheckerSourceFn1515) s ->
  Cache (heap s).

Section Worker.
Variable root : string.
Variable fuel : nat.
Variable args : list word.
Variable initial : mem.
Hypothesis Start : Entries root fuel args initial.
Local Notation route := (Reach root fuel args initial).
Lemma fresh owner n fd s :
  lookup P owner = Some fd -> route owner n (body fd) s -> At owner n (body fd) s.
Proof.
  intros Lookup Path Eq. subst owner. rewrite code in Lookup. injection Lookup as Def.
  subst fd. destruct n as [|k];[exact I|]. exact (enter k s (Start k _ Path)).
Qed.
Lemma path owner n c s : route owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k guard a b s value Path IH Guard|owner k guard a s Path IH Guard
    |owner k guard a s mid Path IH Guard Body
    |owner k outputs f es s values fd Path IH Args Lookup].
  - exact (fresh _ _ _ _ Lookup (@Begin _ _ _ _ fd Lookup)).
  - intros Same. exact (proj1 (IH Same)).
  - intros Same. exact (proj2 (IH Same) mid Prefix).
  - intros Same. pose proof (IH Same value Guard) as Branch. destruct value;exact Branch.
  - intros Same. exact (False_rect _ (IH Same)).
  - intros Same. exact (False_rect _ (IH Same)).
  - exact (fresh _ _ _ _ Lookup (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)).
Qed.
Theorem hits : Hits root fuel args initial.
Proof. intros k s x Path. exact (path _ _ _ _ Path eq_refl x). Qed.
End Worker.
End AguaLPendingMemoSortPath.
Print Assumptions AguaLPendingMemoSortPath.hits.
