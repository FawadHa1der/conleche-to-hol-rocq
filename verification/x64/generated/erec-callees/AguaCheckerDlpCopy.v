From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart013.
Import ListNotations X64Words AguaL AguaLDlpCopy AguaLDlpCopyWords.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_dlp_copy_definition:
 AguaCheckerSourceFn0441=copyFunction "dlp_copy".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_dlp_copy_lookup:
 lookup AguaCheckerSourceProgram "dlp_copy"=Some(copyFunction "dlp_copy").
Proof. rewrite <-checker_dlp_copy_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_dlp_copy_words fuel s destination source amount values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"dlp_copy"
  [destination;source;amount]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 heap final=writeWords(heap s)destination(sourceWords(heap s)source(Z.to_nat(U amount))).
Proof.
 intro Run;exact(AguaLDlpCopyWords.execution_words AguaCheckerSourceProgram fuel "dlp_copy"
  s destination source amount values final checker_dlp_copy_lookup Run).
Qed.
Print Assumptions checker_dlp_copy_words.
