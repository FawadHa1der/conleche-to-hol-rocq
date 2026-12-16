(** Program sites that can change array 145 or consume its prefix.
    A normal exit of a sequence passes a continuation to the suffix.
    A break passes the exit continuation of the innermost loop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingChildRead AguaLPendingChildFold AguaLPendingChildScope
  AguaLPendingChildArrayData AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects AguaLPendingChildArrayData.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildArrayScope.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingChildScope.

Definition pass f := negb (String.eqb f "infer_pis" || String.eqb f "infer_pis_leaf").
Definition special f := String.eqb f "infer_forall" || negb (pass f).
(** Plain pushes are checked at their actual live use sites. The
    independent stack frame covers writes by the lambda owners. *)
Fixpoint quiet c := match c with
  | St32T a _ _ _ => negb (Nat.eqb a 145)
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => pass f
  | _ => true
  end.
Definition check (p:program) := forallb (fun e =>
  negb (ordinary (fst e)) || special (fst e) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma guarded : ArrayClosed 145 hidden P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  ordinary f = true -> special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    intro Yes. rewrite Yes in Head. exact Head.
  - exact (IH Tail owner fd Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U ld64 exec invoke run.
Lemma fixed k f vs s replies t :
  leaf f = true -> invoke P (exec P k) f vs s = Ok (replies,t) ->
  words (heap t) (tier0 145) = words (heap s) (tier0 145).
Proof.
  intros Select Run.
  exact (call_array_preserved 145 hidden P k f vs s replies t guarded
    (leaf_hidden _ Select) Run (tier0 145) eq_refl).
Qed.

Definition Any (_:state) := True.
Definition Exit (Q B:state -> Prop) r (t:state) := match r with
  | Normal => Q t
  | Broke => B t
  | Returned _ => True
  end.
Definition RequireSite owner c s := match c with
  | St32T a _ _ _ => a <> 145%nat
  | Call _ f args => forall values, evalArgs args s = Ok values ->
      Entry f (State (heap s) (localsInit values))
  | Assign x e => D.Supply owner (Assign x e) s
  | _ => True
  end.
Fixpoint Scope (owner:string) (k:nat) (c:stmt) (s:state) (Q B:state -> Prop) {struct c} : Prop :=
  match c with
  | Seq a b => Scope owner k a s (fun u => Scope owner k b u Q B) B
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope owner k a s Q B else Scope owner k b s Q B
  | While test a => exists Inv:state -> Prop, Inv s /\
      forall j u, Inv u ->
        (evalC test u = Ok true -> Scope owner j a u Inv Q) /\
        (evalC test u = Ok false -> Q u)
  | _ => RequireSite owner c s /\ forall r t, step P (exec P k) c s = Ok (r,t) ->
      Post (heap s) (heap t) -> Exit Q B r t
  end.
Definition At owner n c s (Q B:state -> Prop) :=
  match n with O => True | Datatypes.S k => Scope owner k c s Q B end.

Lemma supply owner k c s Q B : Scope owner k c s Q B -> D.Supply owner c s.
Proof.
  intros Context Name Eq. subst owner c. exact (proj1 Context eq_refl eq_refl).
Qed.
Lemma untouched f m vs : pass f = true -> Entry f (State m (localsInit vs)).
Proof.
  intro Outside. split;intro Eq;subst f;discriminate Outside.
Qed.
Lemma clear_site owner c s : owner <> "infer_pis_leaf" -> quiet c = true ->
  RequireSite owner c s.
Proof.
  destruct c;intros Other Quiet;cbn [quiet arraySafeb] in Quiet;cbn [RequireSite]; try exact I.
  - intros Eq. contradiction.
  - intros values _. exact (untouched _ _ _ Quiet).
  - apply negb_true_iff in Quiet. apply Nat.eqb_neq in Quiet. exact Quiet.
Qed.
Lemma free owner k c s (Q B:state -> Prop) :
  owner <> "infer_pis_leaf" -> quiet c = true ->
  (forall t, Q t) -> (forall t, B t) -> Scope owner k c s Q B.
Proof.
  revert k s Q B. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Q B Other Quiet Next Stop;
    try (split;[exact (clear_site owner _ s Other Quiet)|intros flag t _ _;destruct flag;[apply Next|apply Stop|exact I]]).
  - apply andb_true_iff in Quiet as [Left Right].
    exact (IHa k s (fun u => Scope owner k b u Q B) B Other Left
      (fun u => IHb k u Q B Other Right Next Stop) Stop).
  - apply andb_true_iff in Quiet as [Left Right].
    intros [|] _;[exact (IHa k s Q B Other Left Next Stop)|exact (IHb k s Q B Other Right Next Stop)].
  - exists Any. split;[exact I|]. intros j u _. split.
    + intros _. exact (IHa j u Any Q Other Quiet (fun _ => I) Next).
    + intros _. exact (Next u).
Qed.
End AguaLPendingChildArrayScope.
