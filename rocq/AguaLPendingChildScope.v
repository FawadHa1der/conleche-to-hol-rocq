(** Obligations are selected by successful interpreter prefixes and
    evaluated tests. In a while loop one invariant suffices for every
    subsequent fuel and every actual iteration. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingChildRead
  AguaLPendingChildFold AguaLPendingWorkerLevelSites AguaLPendingWorkerLeafEffects
  AguaLPendingLqPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildScope.
Local Notation P := AguaCheckerSourceProgram.
Module S := AguaLPendingWorkerLevelSites.

Definition Arrays root fuel actual initial := forall k s,
  Reach root fuel actual initial "infer_pis_leaf" (Datatypes.S k) (Assign 10 (Var 4)) s ->
  AguaLPendingChildFold.Domain s.
Definition Supply owner a s :=
  owner = "infer_pis_leaf" -> a = Assign 10 (Var 4) -> AguaLPendingChildFold.Domain s.
Lemma supply root fuel actual initial owner k a s :
  Arrays root fuel actual initial ->
  Reach root fuel actual initial owner (Datatypes.S k) a s -> Supply owner a s.
Proof. intros Fields Path Owner Site. subst owner a. exact (Fields k _ Path). Qed.

Fixpoint Scope (owner:string) (k:nat) (c:stmt) (s:state) {struct c} : Prop :=
  match c with
  | Seq a b => Scope owner k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) ->
      AguaLPendingChildRead.Post (heap s) (heap mid) ->
      Supply owner a s -> Scope owner k b mid
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope owner k a s else Scope owner k b s
  | While test a => exists Inv:state -> Prop, Inv s /\
      forall j u, Inv u -> evalC test u = Ok true ->
        Scope owner j a u /\
        forall mid, step P (exec P j) a u = Ok (Normal,mid) -> Inv mid
  | Call _ f args => S.child f = true ->
      forall xs, evalArgs args s = Ok xs -> forall x, In x xs ->
        AguaLPendingWorkerLeafEffects.Present (heap s) x
  | _ => True
  end.
Definition At owner n c s :=
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Local Opaque AguaCheckerSourceProgram invoke exec U W.
Lemma old owner k c s : S.Scope k c s -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Legacy; cbn [Scope]; try exact I.
  - split;[exact (IHa _ _ (proj1 Legacy))|].
    intros mid Run _ _. exact (IHb _ _ (proj2 Legacy mid Run)).
  - intros [|] _;[exact (IHa _ _ (proj1 Legacy))|exact (IHb _ _ (proj2 Legacy))].
  - exists (fun _:state => True). split;[exact I|].
    intros j u _ _. split;[exact (IHa _ _ (S.trivial _ _ _ Legacy))|intros;exact I].
  - exact Legacy.
Qed.
Lemma free owner k c s : S.free c = true -> Scope owner k c s.
Proof. intro Clear. exact (old _ _ _ _ (S.trivial _ _ _ Clear)). Qed.
Lemma loop owner k test a s :
  Scope owner k (While test a) s -> evalC test s = Ok true -> Scope owner k a s.
Proof.
  intros (Inv & Start & Next) Test. exact (proj1 (Next k s Start Test)).
Qed.
Lemma again owner k test a s mid :
  Scope owner k (While test a) s -> evalC test s = Ok true ->
  step P (exec P k) a s = Ok (Normal,mid) -> At owner k (While test a) mid.
Proof.
  intros (Inv & Start & Next) Test Body.
  pose proof (proj2 (Next k s Start Test) mid Body) as After.
  destruct k;[exact I|]. exists Inv. exact (conj After Next).
Qed.
End AguaLPendingChildScope.
