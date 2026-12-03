From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart014.
Import ListNotations X64Words AguaL AguaLErecAlloc AguaLErecAllocMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_erec_alloc_definition:
 AguaCheckerSourceFn0472=allocFunction.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_erec_alloc_lookup:
 lookup AguaCheckerSourceProgram "erec_alloc"=Some allocFunction.
Proof. rewrite <-checker_erec_alloc_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_erec_alloc_meaning fuel s size values final:
 PoolSmall(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_alloc"[size]s=Ok(values,final)->
 locals final=locals s/\exists base,values=[base]/\Outcome(heap s)size base(heap final).
Proof.
 intros Small Run;exact(AguaLErecAllocMeaning.meaning AguaCheckerSourceProgram fuel "erec_alloc"
  s size values final checker_erec_alloc_lookup Small Run).
Qed.
Print Assumptions checker_erec_alloc_meaning.
