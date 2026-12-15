(** The interpreter cannot manufacture an abort class. Check the immediate
    operand of every Stop in the original, pre-inlining program. Calls and
    loops propagate this fact at smaller fuel, including failed calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBoundsOnly AguaLWFProgram.
Import X64Words AguaL AguaLBoundsOnly.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAbortSites.

(** The closed set of names is arbitrary. Taking every name covers
    whole-program code checks. Taking nvFns gives the language-side
    no-verdict criterion of ConAgua/L/ErrSpec.lean. *)
Section Sites.
Variable allowed : word -> bool.
Variable member : string -> bool.

Fixpoint checkedSites c :=
  match c with
  | Stop (Const code) => allowed code
  | Stop _ => false
  | Call _ f _ => member f
  | Seq a b | Ite _ a b => checkedSites a && checkedSites b
  | While _ a => checkedSites a
  | _ => true
  end.

Definition Closed (p : program) :=
  forall f fd, member f = true -> lookup p f = Some fd ->
    checkedSites (body fd) = true.

Lemma all_bodies (p : program) :
  forallb (fun entry => checkedSites (body (snd entry))) p = true -> Closed p.
Proof.
  intros All f fd _ Found.
  apply forallb_forall with (x:=(f,fd)) in All;
    [exact All|eapply AguaLWFProgram.lookup_member; exact Found].
Qed.

Definition Allowed {A} (r : result A) : Prop :=
  match r with Error (Aborted code) => allowed code = true | _ => True end.

Lemma bound_result A (r : result A) : BoundsOnly r -> Allowed r.
Proof.
  destruct r as [v|e]; [intros; exact I|].
  change (e = OutOfBounds -> Allowed (@Error A e)). intros ->. exact I.
Qed.

Lemma bind_result A B (r : result A) (k : A -> result B) :
  Allowed r -> (forall x, Allowed (k x)) -> Allowed (bind r k).
Proof.
  destruct r as [x|e].
  - intros _ Next. exact (Next x).
  - destruct e; intros Good _; exact Good.
Qed.

Lemma args es s : Allowed (evalArgs es s).
Proof.
  induction es as [|e es IH]; cbn [evalArgs]; [exact I|].
  apply bind_result; [apply bound_result, evalE_bounds_only|intro].
  apply bind_result; [exact IH|intros; exact I].
Qed.

Lemma warr_result a s : Allowed (evalWarr a s).
Proof.
  destruct a; [exact I|]. cbn [evalWarr].
  apply bind_result; [apply bound_result, evalE_bounds_only|intros; exact I].
Qed.

Definition Sound (k : stmt -> state -> result (signal * state)) :=
  forall c s, checkedSites c = true -> Allowed (k c s).

Lemma invoke_result p k :
  Closed p -> Sound k ->
  forall f vs s, member f = true -> Allowed (invoke p k f vs s).
Proof.
  intros Program Run f vs s Member. unfold invoke.
  destruct (lookup p f) as [fd|] eqn:Found; [|exact I].
  apply bind_result; [apply Run|intros [r t]; exact I].
  exact (Program f fd Member Found).
Qed.

Lemma step_result p k : Closed p -> Sound k -> Sound (step p k).
Proof.
  intros Program Run c. induction c as
   [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f es|e|g e|a tier i e|dst di src si n|dst di src si n|
    x src i e classes|a tier i e];
    intros s Sites; cbn [checkedSites] in Sites; cbn [step].
  all: try solve [
    repeat (apply bind_result; [first [apply bound_result, evalE_bounds_only |
      apply warr_result | apply args] | intro]);
    try match goal with |- Allowed (if ?b then _ else _) => destruct b end; exact I].
  - apply andb_true_iff in Sites as [C D].
    apply bind_result; [exact (IHc s C)|intros [r t]].
    destruct r; [exact (IHd t D)|exact I|exact I].
  - apply andb_true_iff in Sites as [C D].
    apply bind_result; [apply bound_result, evalC_bounds_only|intros []].
    + exact (IHc s C).
    + exact (IHd s D).
  - apply bind_result; [apply bound_result, evalC_bounds_only|intros []; [|exact I]].
    apply bind_result; [exact (IHc s Sites)|intros [r t]].
    destruct r; [exact (Run (While b c) t Sites)|exact I|exact I].
  - apply bind_result; [exact (args es s)|intro vs].
    apply bind_result; [exact (invoke_result p k Program Run f vs s Sites)|intros [rs t]; exact I].
  - destruct e; try discriminate. exact Sites.
Qed.

Theorem exec_result p fuel : Closed p -> Sound (exec p fuel).
Proof.
  intro Program. induction fuel as [|fuel IH].
  - intros c s _. exact I.
  - exact (step_result p (exec p fuel) Program IH).
Qed.

Theorem run_result p fuel f vs m :
  Closed p -> member f = true -> Allowed (run p fuel f vs m).
Proof.
  intros Program Member. unfold run. apply bind_result.
  - exact (invoke_result p _ Program (exec_result p fuel Program) f vs _ Member).
  - intros [rs t]. exact I.
Qed.

End Sites.
End AguaLAbortSites.
Print Assumptions AguaLAbortSites.run_result.
