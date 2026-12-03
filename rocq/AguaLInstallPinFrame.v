(** Source-only successor. The actual pin_in body has a closed read-only
    footprint containing only its own recursive call. Derive exact state
    preservation without a name-meaning or callee-correctness premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLReadOnlyCalls.
From ConLeche Require Import AguaLPinInCode.
From ConLeche Require Import AguaCheckerPinInMeaning.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaLInstallBranchTrace.
Import ListNotations X64Words AguaL AguaLReadOnlyCalls AguaLPinInCode AguaLInstallBranchTrace.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLInstallPinFrame.
Definition pinCalls name:=String.eqb name "pin_in".
Lemma closed p:lookup p "pin_in"=Some exactPinIn->ReadOnlyClosed pinCalls p.
Proof.
 intros Lookup name fd Allowed Found;unfold pinCalls in Allowed.
 apply String.eqb_eq in Allowed;subst name;rewrite Lookup in Found.
 injection Found as Same;subst fd;vm_compute;reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem execution p fuel arguments s values final:
 lookup p "pin_in"=Some exactPinIn->
 invoke p(exec p fuel)"pin_in"arguments s=Ok(values,final)->final=s.
Proof.
 intros Lookup Run;exact(read_only_call pinCalls p fuel "pin_in" arguments s values final
  (closed p Lookup)eq_refl Run).
Qed.
Theorem concrete fuel arguments s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"arguments s=Ok(values,final)->
 final=s.
Proof. exact(execution AguaCheckerSourceProgram fuel arguments s values final checker_pin_in_lookup). Qed.
Theorem branch_heap fuel s start ciKind vgKind defer:
 Branch AguaCheckerSourceProgram fuel "pin_in" s start ciKind vgKind defer->heap start=heap s.
Proof.
 intro Trace;destruct Trace;try reflexivity.
 all:match goal with
 |Call:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram ?budget)"pin_in" ?arguments ?entry=Ok(?values,?called)|-_=>
  pose proof(concrete budget arguments entry values called Call)as Same;
  rewrite Same;reflexivity
 end.
Qed.
End AguaLInstallPinFrame.
Print Assumptions AguaLInstallPinFrame.branch_heap.
