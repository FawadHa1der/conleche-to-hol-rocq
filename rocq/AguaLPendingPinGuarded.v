(** A push-specific argument invariant at reached calls. For the one
    allowed producer prove Scope directly. All other functions can
    be discharged by the Boolean scan of the generated program. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaAnonCallAllDenotation AguaLArenaNameStorePost
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingGraphState
  AguaLPendingPinTargets AguaCheckerNullaryFind AguaCheckerNullaryPush
  AguaCheckerNullaryIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaAnonCallAllDenotation AguaLArenaNameStorePost
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingGraphState
  AguaLPendingPinTargets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinGuarded.
Local Notation P := AguaCheckerSourceProgram.

Section Call.
Variable Guard : string -> mem -> list word -> Prop.
Variable push : string.
Hypothesis other : forall f m vs, String.eqb f push = false -> Guard f m vs.

Fixpoint plain c := match c with
  | Seq a b | Ite _ a b => plain a && plain b
  | While _ a => plain a
  | Call _ f _ => negb (String.eqb f push)
  | _ => true
  end.

Fixpoint Scope (k:nat) c (s : state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => plain a = true
  | Call _ f args => forall xs, evalArgs args s = Ok xs -> Guard f (heap s) xs
  | _ => True
  end.

Lemma usual k c s : plain c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Safe; cbn [plain] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ A)|intros mid _; exact (IHb _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A) (IHb _ B)).
  - exact Safe.
  - intros values _. apply other. apply negb_true_iff in Safe. exact Safe.
Qed.

Definition checkAll caller (p:program) :=
  forallb (fun e => String.eqb (fst e) caller || plain (body (snd e))) p.
Lemma closed caller p : checkAll caller p = true -> forall owner fd,
  lookup p owner = Some fd -> String.eqb owner caller = false ->
  plain (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup No; [discriminate|].
  cbn [checkAll forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    rewrite No in Head. exact Head.
  - exact (IH Tail owner fd Lookup No).
Qed.

Local Opaque AguaCheckerSourceProgram.
Definition Bodies := forall f fd k m xs,
  lookup P f = Some fd -> Scope k (body fd) (State m (localsInit xs)).
Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scope k c s end.

Theorem restrict fuel initial owner n c s :
  Bodies -> site fuel initial owner n c s -> AtFuel n c s.
Proof.
  intros Support Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    exact (Support "intern_all_pins" fd k initial [] Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (Support f fd j (heap s) values Lookup).
Qed.

End Call.
End AguaLPendingPinGuarded.
Print Assumptions AguaLPendingPinGuarded.restrict.
