(** Direct port of the no-verdict test and its run-time consequence
    in ConAgua/L/ErrSpec.lean. A missing function is permitted by
    closedNV because lookup failure itself has class zero. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbortSites AguaLStatementContract
  AguaLAbortClass AguaLCheckerVerdictData AguaCheckerSourceProgram.
Import X64Words AguaLAbortSites AguaLStatementContract AguaLAbortClass.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNoVerdict.

Definition zero code := X64Words.eqb (classBits code) (W 0).
Definition contains (fs : list string) f := existsb (String.eqb f) fs.
Definition noV fs := checkedSites zero (contains fs).
Definition closedNV p fs := forallb (fun f =>
  match AguaL.lookup p f with
  | Some fd => noV fs (AguaL.body fd)
  | None => true
  end) fs.

Lemma contains_spec fs f : contains fs f = true <-> In f fs.
Proof.
  unfold contains. rewrite existsb_exists. split.
  - intros (g & Member & Same). apply String.eqb_eq in Same. now subst g.
  - intro Member. exists f. exact (conj Member (String.eqb_refl f)).
Qed.

Lemma closedNV_lookup p fs :
  closedNV p fs = true -> Closed zero (contains fs) p.
Proof.
  unfold closedNV. intros All f fd Member Found.
  apply forallb_forall with (x:=f) in All; [|now apply contains_spec].
  rewrite Found in All. exact All.
Qed.

(** Keep the test abstract when reducing the four error cases.
    In particular the kernel need not normalize a 64-bit mask here. *)
Lemma allowed_error (test : word -> bool) A (r : AguaL.result A) e :
  test (W 0) = true -> Allowed test r -> r = AguaL.Error e ->
  test (errorCode e) = true.
Proof.
  intros Plain Good Run. rewrite Run in Good.
  destruct e; [exact Plain|exact Plain|exact Plain|exact Good].
Qed.

Lemma zero_allowed : zero (W 0) = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque classBits W X64Words.eqb.
Lemma zero_spec code : zero code = true -> classBits code = W 0.
Proof. unfold zero. exact (proj1 (X64Words.eqb_spec (classBits code) (W 0))). Qed.

Lemma error_class A (r : AguaL.result A) e :
  Allowed zero r -> r = AguaL.Error e -> cls e = W 0.
Proof.
  unfold cls. intros Good Run. exact (zero_spec (errorCode e)
    (allowed_error zero A r e zero_allowed Good Run)).
Qed.

Theorem invoke_nv p fs fuel f vs s e :
  closedNV p fs = true -> In f fs ->
  AguaL.invoke p (AguaL.exec p fuel) f vs s = AguaL.Error e -> cls e = W 0.
Proof.
  intros All Member.
  pose proof (closedNV_lookup p fs All) as Safe.
  exact (error_class _ _ e (invoke_result zero (contains fs) p _ Safe
    (exec_result zero (contains fs) p fuel Safe) f vs s
    (proj2 (contains_spec fs f) Member))).
Qed.

(** AguaL.run uses the empty initial locals and returns just the heap
    and values from invoke, as in the upstream definition of callE. *)
Theorem callE_nv p fs fuel f vs m e :
  closedNV p fs = true -> In f fs ->
  AguaL.run p fuel f vs m = AguaL.Error e -> cls e = W 0.
Proof.
  intros All Member. exact (error_class _ _ e
    (run_result zero (contains fs) p fuel f vs m
      (closedNV_lookup p fs All) (proj2 (contains_spec fs f) Member))).
Qed.

Local Transparent classBits W X64Words.eqb.
Lemma checker_closed : closedNV AguaCheckerSourceProgram nvFns = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram nvFns AguaL.run.
Theorem checker_nv fuel f vs m e :
  In f nvFns -> AguaL.run AguaCheckerSourceProgram fuel f vs m = AguaL.Error e ->
  cls e = W 0.
Proof.
  exact (callE_nv AguaCheckerSourceProgram nvFns fuel f vs m e checker_closed).
Qed.

End AguaLNoVerdict.
Print Assumptions AguaLNoVerdict.invoke_nv.
Print Assumptions AguaLNoVerdict.checker_nv.
