(** Source-only exact binding of original checker function 868. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLIwReset.
From ConLeche Require Import AguaCheckerSourcePart027.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_iw_reset_definition:AguaCheckerSourceFn0868=exactIwReset.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_iw_reset_lookup:lookup AguaCheckerSourceProgram "iw_reset"=Some exactIwReset.
Proof. rewrite <-checker_iw_reset_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_iw_reset fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_reset"[]s=Ok(values,final)->
 values=[]/\final=State(iwResetMemory(heap s))(locals s)/\
 bound(W 200)(words(heap s)(tier0 1))=true.
Proof. exact(execution AguaCheckerSourceProgram fuel "iw_reset" s values final checker_iw_reset_lookup). Qed.
Print Assumptions checker_iw_reset.
