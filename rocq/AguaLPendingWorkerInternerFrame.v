(** Each of the sixteen actual worker interners has a single constructor
    footprint. This check covers the complete call, including both find
    calls, hash and equality helpers, and either tier's grow path. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaHandle AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
  AguaLExtraProtectedWrites AguaLPendingPinPushes AguaLPendingLqPath
  AguaLPendingWorkerGraphCode
  AguaCheckerSourceProgram AguaLInlineBody.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaHandle AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
  AguaLExtraProtectedWrites AguaLPendingPinPushes AguaLPendingLqPath
  AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerInternerFrame.
Local Notation P := AguaCheckerSourceProgram.

Definition label c := match c with
  | CApp => "app"
  | CBVar => "bvar"
  | CConst => "const"
  | CForall => "forall"
  | CFVar => "fvar"
  | CIMax => "imax"
  | CLam => "lam"
  | CLet => "letE"
  | CLit => "lit"
  | CLevels => "ls"
  | CMax => "max"
  | CParam => "param"
  | CProj => "proj"
  | CSort => "sort"
  | CSucc => "succ"
  | CZero => "zero"
  | CAnon | CStr | CNum => ""
end.
Definition intern c := String.append "intern_" (label c).
Definition arity c := match c with
  | CZero => 0%nat
  | CParam | CSucc | CBVar | CSort => 1%nat
  | CLet | CProj => 3%nat
  | _ => 2%nat
end.
Definition valid c := match constructorKind c with NameKind => false | _ => true end.
Lemma cover f : interner f = true -> exists c, valid c = true /\ f = intern c.
Proof.
  intro Seen. unfold interner in Seen. apply existsb_exists in Seen as [g [Member Same]].
  apply String.eqb_eq in Same. subst f.
  destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]]]]; subst g.
  - exists CApp. split; reflexivity.
  - exists CBVar. split; reflexivity.
  - exists CConst. split; reflexivity.
  - exists CForall. split; reflexivity.
  - exists CFVar. split; reflexivity.
  - exists CIMax. split; reflexivity.
  - exists CLam. split; reflexivity.
  - exists CLet. split; reflexivity.
  - exists CLit. split; reflexivity.
  - exists CLevels. split; reflexivity.
  - exists CMax. split; reflexivity.
  - exists CParam. split; reflexivity.
  - exists CProj. split; reflexivity.
  - exists CSort. split; reflexivity.
  - exists CSucc. split; reflexivity.
  - exists CZero. split; reflexivity.
Qed.

Definition permits c f := valid c &&
  existsb (String.eqb f) [intern c; String.append (label c) "_find"; procedure c;
    "lit_hash"; "limbs_eq"; "lit_match"; "ls_match"].
Definition effect c := extraStoreWrites (recordArray (constructorSchema c))
  (slotArray (constructorSchema c)) (column c) (countAddress (constructorSchema c))
  (permits c).
Definition checkedBodies c (p : program) := forallb (fun entry =>
  negb (permits c (fst entry)) || effect c (body (snd entry))) p.
Lemma bodies c : checkedBodies c P = true.
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma whole c p :
  checkedBodies c p = true ->
  ExtraStoreProgram (recordArray (constructorSchema c))
    (slotArray (constructorSchema c)) (column c) (countAddress (constructorSchema c))
    (permits c) p.
Proof.
  induction p as [|[key decl] tail IH]; intros Totals f fd Good Find; [discriminate|].
  cbn [checkedBodies forallb fst snd] in Totals.
  apply andb_true_iff in Totals as [One Rest].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as Equal. subst fd.
    rewrite Good in One. exact One.
  - exact (IH Rest _ _ Good Find).
Qed.

Local Opaque exec invoke.
Theorem frame c k values s vs t :
  valid c = true ->
  invoke P (exec P k) (intern c) values s = Ok (vs,t) ->
  Footprint c (heap s) (heap t).
Proof.
  intros Good Run.
  assert (Permit : permits c (intern c) = true).
  { unfold permits. rewrite Good. cbn [existsb]. rewrite String.eqb_refl. reflexivity. }
  destruct (@call_extra_store_frame _ _ (column c) _ _ P k _ _ _ _ _
    (records_ctl_distinct _ (constructor_schema_wf c))
    (slots_ctl_distinct _ (constructor_schema_wf c))
    ltac:(destruct c; discriminate) (whole _ _ (bodies c)) Permit Run)
    as [Arrays Control _ _ Sizes].
  constructor.
  - intros a X R S Other. exact (Arrays a R S X Other).
  - exact Control.
  - exact (Sizes _).
Qed.

Fixpoint counts c cmd := match cmd with
  | Seq a b | Ite _ a b => counts c a && counts c b
  | While _ a => counts c a
  | Call _ f args => negb (String.eqb f (intern c)) || Nat.eqb (List.length args) (arity c)
  | _ => true
end.
Definition sizes c (p : program) := forallb (fun e => counts c (body (snd e))) p.
Lemma sized c : sizes c P = true.
Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma lookup_sizes c p : sizes c p = true ->
  forall f fd, lookup p f = Some fd -> counts c (body fd) = true.
Proof.
  induction p as [|[key decl] tail IH]; intros Sizes f fd Find; [discriminate|].
  cbn [sizes forallb snd] in Sizes. apply andb_true_iff in Sizes as [One Rest].
  cbn [lookup] in Find. destruct (String.eqb f key).
  - injection Find as Same. subst fd. exact One.
  - exact (IH Rest _ _ Find).
Qed.
Local Opaque AguaCheckerSourceProgram.
Lemma path_sizes c root fuel actual initial owner n cmd s :
  Reach root fuel actual initial owner n cmd s -> counts c cmd = true.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (lookup_sizes c _ (sized c) _ _ Lookup).
  - cbn [counts] in IH. exact (proj1 (proj1 (andb_true_iff _ _) IH)).
  - cbn [counts] in IH. exact (proj2 (proj1 (andb_true_iff _ _) IH)).
  - cbn [counts] in IH. apply andb_true_iff in IH as [A B]. destruct value;assumption.
  - exact IH.
  - exact IH.
  - exact (lookup_sizes c _ (sized c) _ _ Lookup).
Qed.

Theorem size c root fuel actual initial owner n outputs args s values :
  Reach root fuel actual initial owner n (Call outputs (intern c) args) s ->
  evalArgs args s = Ok values -> List.length values = arity c.
Proof.
  intros Path Args. pose proof (path_sizes c _ _ _ _ _ _ _ _ Path) as Size.
  cbn [counts] in Size. rewrite String.eqb_refl in Size.
  rewrite (@AguaLInlineBody.eval_args_length args s values Args).
  apply Nat.eqb_eq. exact Size.
Qed.
End AguaLPendingWorkerInternerFrame.
Print Assumptions AguaLPendingWorkerInternerFrame.cover
  AguaLPendingWorkerInternerFrame.frame AguaLPendingWorkerInternerFrame.size.
